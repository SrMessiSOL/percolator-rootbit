"""One persistent bank per ELF. Build the full economic state through public instructions."""
from struct import pack, pack_into, unpack_from
from solders.compute_budget import set_compute_unit_limit

from check import (Account, AccountMeta, FailedTransactionMetadata, Instruction, Keypair,
                   LiteSVM, Pubkey, SLOT, Transaction, create_account)
from matcher_cases import IX, responder
from history_promises import check_snapshot, self_check
from cpi_receipts import reconcile
from scale.matrix.lean_init import TOKEN, SYSTEM, trace

CAPITAL = 10_000
RENT = 10**8


def economic_path(image, lean, *, baseline=None, costs=None, budget_checks=False, public_exit=False,
                  audit_steps=None):
    # Disposable local keys. Never use these deterministic seeds on a network.
    wallets = [Keypair.from_seed(bytes([i]) * 32) for i in range(121, 139)]
    keys = [w.pubkey() for w in wallets]
    (payer, dex, buyer, seller, bid, ask, oracle, mint, source, destination,
     m1, m2, m3, context, matcher, program, refund, funder) = keys
    markets = [m1, m2, m3]
    vault, _ = Pubkey.find_program_address([b"dvlt", bytes(dex)], program)
    watched = (set(keys) - {program, matcher}) | {vault}
    banks = []
    prices = [1_000_000] * 3
    issued = 2 * CAPITAL
    # The test begins with a quote mint, two external token balances and a
    # responder. No DEX, vault, portfolio or market exists in either bank.
    for binary in (lean, image, baseline):
        if binary is None:
            continue
        vm = LiteSVM()
        vm.warp_to_slot(SLOT)
        vm.airdrop(payer, 10**9)
        vm.airdrop(funder, 2 * 10**9)
        vm.add_program(program, binary)
        vm.add_program(matcher, responder(True))
        vm.set_account(context, Account(RENT, bytes(160), matcher))
        for key in (buyer, seller, oracle, refund):
            vm.set_account(key, Account(RENT, b"", SYSTEM))
        data = bytearray(82)
        pack_into("<QBB", data, 36, issued, 6, 1)
        vm.set_account(mint, Account(RENT, bytes(data), TOKEN))
        for key, owner in ((source, buyer), (destination, seller)):
            data = bytearray(165)
            pack_into("<32s32sQ", data, 0, bytes(mint), bytes(owner), CAPITAL)
            data[108] = 1
            vm.set_account(key, Account(RENT, bytes(data), TOKEN))
        banks.append(vm)

    def states(vm):
        return {k: vm.get_account(k) for k in watched}

    def amount(vm, key, at):
        return unpack_from("<Q", vm.get_account(key).data, at)[0]

    def call(tag, roles, data=b"", signed=(), writable=()):
        return Instruction(program, bytes([tag]) + data, [
            AccountMeta(key, key in signed, key in writable) for key in roles])

    def allocate(key, length):
        return create_account(dict(from_pubkey=funder, to_pubkey=key, lamports=RENT, space=length, owner=program))

    receipts = []
    covered = set()
    audited = []
    cpi_audited = []
    budget_rows = []
    self_check()

    def submit(name, instructions, failure=None):
        required = {a.pubkey for ix in instructions for a in ix.accounts if a.is_signer}
        required.add(payer)
        signed = [w for w in wallets if w.pubkey() in required]
        tx = Transaction.new_signed_with_payer(instructions, payer, signed, banks[0].latest_blockhash())
        assert len(bytes(tx)) <= 1232, (name, len(bytes(tx)))
        rows = []
        starts = []
        for vm in banks:
            before = states(vm)
            starts.append(before)
            result = vm.send_transaction(tx)
            failed = isinstance(result, FailedTransactionMetadata)
            err = result.err() if failed else None
            assert failed == (failure is not None), (name, err)
            meta = result.meta() if failed else result
            after = states(vm)
            assert after[payer].lamports == before[payer].lamports - meta.fee()
            if failed:
                assert err.index == failure and after == {**before, payer: after[payer]}, (name, err)
            tokens = sum(amount(vm, k, 64) for k in (source, destination, vault))
            assert tokens == issued, (name, tokens)
            audited.append(check_snapshot(after, program=program, dex=dex, vault=vault,
                                          mint=mint, token=TOKEN))
            logs = [s for s in meta.logs() if s.startswith("Program log:")]
            calls = trace(tx, meta)
            cpi_audited.append(reconcile(before, after, calls, token=TOKEN, mint=mint, failed=failed))
            rows.append((after, err, meta.fee(), logs, calls, meta.return_data(), meta.compute_units_consumed()))
        for row in rows[1:]:
            assert rows[0][:-1] == row[:-1], (name, rows[0][1], row[1])
        if audit_steps is not None:
            from history_ledger import observe
            assert all(start == starts[0] for start in starts[1:]), (name, "different pre-states")
            observations = [
                observe(name, tx, instructions, start, row[0], row[4], failure,
                        program=program, payer=payer, dex=dex, vault=vault, mint=mint, token=TOKEN)
                for start, row in zip(starts, rows, strict=True)]
            assert all(step == observations[0] for step in observations[1:]), (name, "different ledgers")
            audit_steps.append(dict(index=len(receipts) + 1, **observations[0]))
        if budget_checks and name in ("match three markets", "refresh both owners", "close positions"):
            # These three valid operations occur at SLOT + 1. Reuse all
            # original pre-state snapshots in fresh, disposable local banks.
            # Different CU ceilings are new signed messages; never fold these
            # observations into the original differential or CU totals.
            assert failure is None
            binaries = [lean, image] + ([baseline] if baseline is not None else [])
            reply = responder(True)
            for limit in (1_000, 10_000, 200_000):
                trials = []
                for binary, before, expected in zip(binaries, starts, rows, strict=True):
                    scratch = LiteSVM()
                    scratch.warp_to_slot(SLOT + 1)
                    scratch.add_program(program, binary)
                    scratch.add_program(matcher, reply)
                    for key, account in before.items():
                        if account is not None:
                            scratch.set_account(key, account)
                    trials.append(scratch)
                limited = Transaction.new_signed_with_payer(
                    [set_compute_unit_limit(limit), *instructions], payer, signed,
                    trials[0].latest_blockhash())
                assert len(bytes(limited)) <= 1232
                outcomes = []
                for scratch, before, expected in zip(trials, starts, rows, strict=True):
                    result = scratch.send_transaction(limited)
                    rejected = isinstance(result, FailedTransactionMetadata)
                    meta = result.meta() if rejected else result
                    after = states(scratch)
                    assert after[payer].lamports == before[payer].lamports - meta.fee()
                    if rejected:
                        assert after == {**before, payer: after[payer]}, (name, limit)
                    else:
                        assert after == expected[0], (name, limit)
                    check_snapshot(after, program=program, dex=dex, vault=vault,
                                   mint=mint, token=TOKEN)
                    outcomes.append(("reject" if rejected else "commit", meta.compute_units_consumed()))
                if limit == 200_000:
                    assert all(result == "commit" for result, _ in outcomes), (name, limit)
                budget_rows.append((name, limit, tuple(outcomes)))
        if costs is not None:
            costs.append((name, failure is not None, len(bytes(tx)), rows[1][-1], rows[0][-1],
                          rows[2][-1] if baseline is not None else None))
        receipts.append((name, rows[1][-1], rows[0][-1]))
        if failure is None:
            covered.update(ix.data[0] for ix in instructions if ix.program_id == program)
        return rows[0][3]

    submit("exchange", [allocate(dex, 80), call(0, [dex, funder, mint, vault, TOKEN, SYSTEM], b"\0",
                                               [dex, funder], [dex, funder, vault])])
    for market in markets:
        terms = pack("<10Q", 380, 80, 1, 10, 10, 10**12, 100, 1, 0, 0)
        submit("create market", [allocate(market, 472), call(2, [dex, market, mint, oracle],
            terms + bytes(buyer) * 3 + bytes(refund) + pack("<Q", 25), [market], [dex, market])])
    for vm in banks:
        vm.warp_to_slot(SLOT + 1)
    submit("publish marks", [call(4, [m, oracle], pack("<Q", price), [oracle], [m])
                             for m, price in zip(markets, prices, strict=True)])

    def transfer(tag, account, user, token, value):
        return call(tag, [dex, account, user, token, mint, vault, TOKEN], pack("<Q", value),
                    [user], [account, token, vault])

    portfolios = [(bid, buyer, source), (ask, seller, destination)]
    for portfolio, owner, token in portfolios:
        submit("open and deposit", [allocate(portfolio, 904), call(5, [dex, portfolio, owner],
               signed=[portfolio, owner], writable=[portfolio]), transfer(6, portfolio, owner, token, 8000)])
    submit("fund pots", [transfer(8, m1, buyer, source, 50), transfer(24, m1, buyer, source, 30)])
    submit("set matcher", [call(22, [ask, seller, context], signed=[seller], writable=[ask])])
    both = [bid, ask, *markets]
    request = pack("<BBQQ", 0, 1, 1000, 1_000_000) * 3
    matched = call(23, [dex, bid, buyer, ask, matcher, context, IX, *markets],
                   request, [buyer], [*both, context])
    submit("late failure after matcher", [matched, transfer(7, bid, buyer, source, CAPITAL)], 1)
    submit("match three markets", [matched])
    submit("refresh both owners", [call(10, [dex, p, *markets], writable=[p, *markets]) for p in (bid, ask)])
    close = call(11, [dex, ask, bid, seller, buyer, *markets], pack("<BBQQ", 1, 1, 1000, 0) * 3,
                 [buyer, seller], both)
    submit("close positions", [close])
    submit("reclaim pots", [transfer(9, m1, buyer, source, 50), transfer(25, m1, buyer, source, 30)])
    submit("rewards", [transfer(21, m, buyer, source, 0) for m in markets])
    for portfolio, owner, token in portfolios:
        submit("redeem and close", [transfer(7, portfolio, owner, token, 7997),
               call(19, [portfolio, owner], signed=[owner], writable=[portfolio, owner])])
    for vm in banks:
        vm.warp_to_slot(SLOT + 102)
    submit("wind down markets", [call(14, [market], writable=[market]) for market in markets])
    submit("reject resolution in same slot", [call(16, [markets[0]], writable=[markets[0]])], 0)
    for vm in banks:
        assert all(amount(vm, market, 456) == SLOT + 102 for market in markets)
        vm.warp_to_slot(SLOT + 103)
    for market in markets:
        submit("resolve and refund", [call(16, [market], writable=[market]),
               call(26, [market, refund], writable=[market, refund])])
    for vm in banks:
        assert all(vm.get_account(k) is None for k in (*markets, bid, ask))
        assert vm.get_balance(refund) == 4 * RENT
        assert amount(vm, vault, 64) == 0
        assert amount(vm, source, 64) == CAPITAL + 3
        assert amount(vm, destination, 64) == CAPITAL - 3
    # A fourth market on the same DEX. A short position first loses its
    # maintenance coverage, then goes into debt after a partial takeover.
    new = [Keypair.from_seed(bytes([i]) * 32) for i in range(141, 145)]
    wallets.extend(new)
    market, long, short, taker = [w.pubkey() for w in new]
    watched.update((market, long, short, taker))
    terms = pack("<10Q", 380, 80, 1, 0, 10, 10**12, 100, 1, 0, 0)
    submit("fourth market", [allocate(market, 472), call(2, [dex, market, mint, oracle],
        terms + bytes(buyer) * 3 + bytes(refund) + pack("<Q", 25), [market], [dex, market])])
    actors = [(long, buyer, source), (short, seller, destination), (taker, oracle, source)]
    for portfolio, owner, token in actors:
        signer = seller if token == destination else buyer
        submit("fund portfolio", [allocate(portfolio, 904), call(5, [dex, portfolio, owner],
               signed=[portfolio, owner], writable=[portfolio]), transfer(6, portfolio, signer, token, 400)])

    def tick(n):
        for vm in banks:
            vm.warp_to_slot(SLOT + 104 + n * 2)
        submit(f"price {n}", [call(4, [market, oracle], pack("<Q", 1_000_000 + n * 1000), [oracle], [market])])

    tick(0)
    submit("open leveraged pair", [call(11, [dex, long, short, buyer, seller, market],
           pack("<BBQQ", 0, 0, 10_000, 0), [buyer, seller], [long, short, market])])
    for n in range(1, 34):
        tick(n)

    def walk(portfolio, op=10):
        return call(op, [dex, portfolio, market], writable=[portfolio, market])

    submit("refresh short", [walk(short)])
    submit("reject dust", [call(15, [dex, short, taker, oracle, market], pack("<Q", 500),
                                [oracle], [short, taker, market])], 0)
    submit("take part", [call(15, [dex, short, taker, oracle, market], pack("<Q", 1000),
                                [oracle], [short, taker, market])])
    for n in range(34, 47):
        tick(n)
    submit("liquidate", [walk(short, 12)])
    for vm in banks:
        vm.warp_to_slot(SLOT + 300)
        assert vm.get_account(market).data[4] == 1
        assert amount(vm, market, 456) == SLOT + 196
    for portfolio in (long, taker):
        submit("settle and clear", [walk(portfolio), call(13, [market, portfolio], writable=[market, portfolio])])
    submit("wrong claim slot rolls back resolution", [call(16, [market], writable=[market]),
           call(17, [market, long], bytes([1]), writable=[market, long])], 1)
    submit("resolve and claim", [call(16, [market], writable=[market]),
                                 call(17, [market, long], b"\0", writable=[market, long])])
    # 33 ticks cost the short 330. A further 13 cost the taker 13
    # and the short 117. The latter can pay only its final 70.
    payouts = (813, 0, 387)
    for vm in banks:
        assert tuple(amount(vm, p, 104) for p, _, _ in actors) == payouts
    for (portfolio, owner, token), value in zip(actors, payouts, strict=True):
        if public_exit and portfolio == short:
            # The short became bankrupt through the public trade, takeover and
            # liquidation path. Pay the unrelated matcher account, which holds
            # live data. Only the fee payer signs. A failed second close must
            # undo the entire transfer before a fresh transaction can collect.
            close_public = call(27, [short, context], writable=[short, context])
            before = states(banks[0])
            account, recipient = before[short], before[context]
            assert account.data[4:8] == pack("<I", 1) and account.lamports == RENT
            assert not any(account.data[104:136]) and not any(account.data[136::96])
            assert recipient.owner == matcher and recipient.data
            event = [f"Program log: 0x1b, {SLOT + 300:#x}, 0x0, 0x0, 0x0"]
            reverted = submit("repeat public exit", [close_public, close_public], 1)
            committed = submit("public exit", [close_public])
            assert reverted == committed == event
            paid = Account(recipient.lamports + account.lamports, recipient.data, recipient.owner,
                           recipient.executable, recipient.rent_epoch)
            for vm in banks:
                after = states(vm)
                assert after == {**before, short: None, context: paid, payer: after[payer]}
            continue
        redeem = [transfer(7, portfolio, owner, token, value)] if value else []
        submit("exit", [*redeem, call(19, [portfolio, owner], signed=[owner], writable=[portfolio, owner])])
    submit("final market refund", [call(26, [market, refund], writable=[market, refund])])
    for vm in banks:
        assert all(vm.get_account(k) is None for k in (market, long, short, taker))
        assert vm.get_balance(refund) == 5 * RENT
        assert amount(vm, vault, 64) == 0
        assert amount(vm, source, 64) == CAPITAL + 403
        assert amount(vm, destination, 64) == CAPITAL - 403
    assert len(receipts) == (87 if public_exit else 86)
    assert len(audited) == len(receipts) * len(banks)
    peaks = tuple(map(max, zip(*audited, strict=True)))
    assert peaks[0] >= 3 and peaks[1] >= 3 and peaks[2] >= 6 and peaks[3] > 0, peaks
    print(f"Independent history promises checked on {len(audited)} bank snapshots; "
          f"peak markets, portfolios, places and recorded money: {peaks}", flush=True)
    assert len(cpi_audited) == len(audited)
    transfers, initializations, rollbacks = tuple(map(sum, zip(*cpi_audited, strict=True)))
    assert transfers > 0 and initializations == len(banks) and rollbacks == (5 if public_exit else 4) * len(banks)
    print(f"Independent CPI receipts: {transfers} checked transfers, {initializations} initializations, "
          f"{rollbacks} token rollbacks across {len(cpi_audited)} snapshots", flush=True)
    if budget_checks:
        assert len(budget_rows) == 9
        print("Separate compute-ceiling replays (Lean, Rootbit, previous if supplied):")
        for name, limit, outcomes in budget_rows:
            print(f"{name} | {limit} CU | {outcomes}", flush=True)
    return receipts, covered
