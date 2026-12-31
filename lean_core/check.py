"""Replay Lean Core operations in signed, isolated LiteSVM banks."""

import argparse
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
from struct import pack
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "tests"))
from toolchain import use_rootbit

use_rootbit()
from rb.dispatch import bundle
from tools.check_bundle import check_bundle
from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import create_account
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import (
    InstructionErrorCustom, InstructionErrorFieldless, TransactionErrorInstructionError,
)

from oracle import Call, expected
from market_cases import market_cases, error_gaps
from invariants import check_invariants
from position_cases import active_cases, position_cases
from price_cases import price_cases
from refresh_cases import linked_cases, refresh_cases
from trade_cases import trade_cases, trade_limits
from paired_cases import paired_cases
from liquidation_cases import liquidation_cases


LEAN_SHA = "2a94fa018410792e97ab8cd5bef1de4267a45a4d18a7608510ac08040ef2ff89"
ROOTBIT_SHA = "87d1cb4bdf1f8c79edbc48be234c1eeb07422dbb2433760334c25110e3c82ba5"
DEPOSIT = 10**8
SLOT = 500_000_000


def plan():
    files = [(2, "create_market.root"), (4, "update_oracle.root"), (5, "new_portfolio.root"), (6, "deposit_collateral.root"),
             (7, "withdraw_collateral.root"), (8, "deposit_pot.root"), (9, "withdraw_pot.root"),
             (10, "refresh.root"), (11, "trade_empty.root"), (11, "trade.root"),
             (11, "trade_two.root"), (12, "liquidate.root"),
             (13, "clear_position.root"), (14, "start_wind_down.root"), (16, "resolve_market.root"),
             (17, "claim_resolved.root"), (21, "withdraw_pot.root"), (22, "set_matcher.root"),
             (24, "deposit_pot.root"), (25, "withdraw_pot.root")]
    expected_handlers = {(2,), (4,), (5,), (6,), (7,), (8, 24), (9, 21, 25),
                         (10,), (11, 5), (11,), (11, 7), (12,), (13,), (14,), (16,), (17,), (22,)}
    routes = [(tag, (HERE / name).read_text(encoding="utf-8")) for tag, name in files]
    errors = {
        "instruction": "InvalidInstructionData",
        "target.spl": "IncorrectProgramId",
        "accounts": "NotEnoughAccountKeys",
        "extra_accounts": "InvalidArgument",
        "signer.owner": "MissingRequiredSignature",
        "signer.portfolio": "MissingRequiredSignature",
        "signer.authority": "MissingRequiredSignature",
        "custom.33": "AccountAlreadyInitialized",
        "signer.market": "MissingRequiredSignature",
        "signer.payer": "MissingRequiredSignature",
        "mut.dex": "InvalidAccountData",
        "owner.goal": "IllegalOwner",
        "size.goal": "InvalidAccountData",
        "mut.goal": "InvalidAccountData",
        "custom.31": "AccountNotRentExempt",
        "custom.34": "ArithmeticOverflow",
        "custom.35": "InvalidArgument",
        "owner.markets": "IllegalOwner",
        "size.markets": "InvalidAccountData",
        "duplicate.markets": 109,
        "owner.resolution": "IllegalOwner",
        "size.resolution": "InvalidAccountData",
        "mut.resolution": "InvalidAccountData",
        "alias.portfolio.resolution": 1,
        "owner.market": "IllegalOwner",
        "size.market": "InvalidAccountData",
        "mut.market": "InvalidAccountData",
        "owner.dex": "IllegalOwner",
        "owner.portfolio": "IllegalOwner",
        "size.dex": "InvalidAccountData",
        "size.portfolio": "InvalidAccountData",
        "mut.portfolio": "InvalidAccountData",
        "custom.32": "InvalidAccountData",
        "alias": 109,
        "alias.authority.portfolio": 1,
        "alias.context.portfolio": 1,
        "alias.context.authority": 1,
        "alias.authority.market": 1,
        "owner.exchange": "IllegalOwner",
        "size.exchange": "InvalidAccountData",
        "duplicate.books": "InvalidAccountData",
        "alias.portfolio.exchange": "InvalidAccountData",
        "alias.ask.bid": "InvalidArgument",
        "alias.seller.buyer": "InvalidArgument",
        "custom.50": "InvalidInstructionData",
        "custom.51": "IllegalOwner",
    }
    for name in ("bid", "ask", "first", "second"):
        errors.update({"mut." + name: "InvalidAccountData", "size." + name: "InvalidAccountData",
                       "owner." + name: "IllegalOwner"})
    for role in ("buyer", "seller"):
        errors["signer." + role] = "MissingRequiredSignature"
    suffixes = {source for tag, source in routes if tag in (6, 7, 8, 9, 11, 21, 24, 25)}
    options = dict(decode_first=True, typed_ranges=True, record_bounds=True,
                   register_alloc=True, errors=errors, trailing_inputs=suffixes)
    return routes, options, expected_handlers


def compile_core():
    routes, options, expected_handlers = plan()
    image = bundle(routes, **options)
    report = check_bundle(routes, image, reads=True, **options)
    # Distinguish the three linked entry bodies sharing selector 11 by
    # their typed IR, independent of placement or dispatch order.
    from rb.ir import encode_typed
    variants = {sha256(encode_typed(src)[0]).hexdigest(): arity
                for arity, src in zip((5, 6, 7), (s for t, s in routes if t == 11), strict=True)}
    assert len(variants) == 3
    handlers = {}
    for handler in report["handlers"]:
        key = tuple(handler["selectors"])
        if key == (11,):
            arity = variants[handler["ir_sha256"]]
            if arity != 6:
                key = (11, arity)
        assert key not in handlers
        handlers[key] = handler
    assert set(handlers) == expected_handlers
    reads = {
        (6,): {"dex": [4, 1]}, (8, 24): {"dex": [4, 1]},
        (7,): {"portfolio": [1, 1] + [8] * 5, "m": [4] + [8] * 7 + [1] + [8] * 5},
        (10,): {"portfolio": [1, 1, 8, 1] + [8] * 9},
        (11, 5): {"bid": [1, 8, 8, 8], "ask": [1, 8, 8, 8]},
        (11,): {"bid": [1, 8, 1] + [8] * 6, "ask": [1, 8, 1] + [8] * 6},
        (12,): {"portfolio": [1, 1, 8, 1] + [8] * 4 + [1] + [8] * 5},
        (13,): {"portfolio": [1, 8, 1] + [8] * 7},
        (17,): {"portfolio": [1, 1, 8, 8, 8]},
    }
    # The offset is the byte position in the first of eight 96-byte
    # records. Non-loop positions require a separate predicate or remainder
    # witness below, or the physical checked access.
    trade_offsets = [136, 144, 137, 184, 192, 200, 208, 216, 224]
    record_offsets = {
        ((7,), "portfolio"): [136, 137, 192, 184, 208, 216, 224],
        ((10,), "portfolio"): [136, 136, 144] + [None] * 7 + [208, 216, 224],
        ((12,), "portfolio"): [136, 136, 144] + [None] * 8 + [208, 216, 224],
        ((11, 5), "bid"): [136, 208, 216, 224],
        ((11, 5), "ask"): [136, 208, 216, 224],
        ((11,), "bid"): trade_offsets,
        ((11,), "ask"): trade_offsets,
        ((13,), "portfolio"): [136, 144] + [None] * 8,
    }
    writes = {(5,): [("portfolio", "clear", 72)], (10,): [("portfolio", "word", 136)] * 7,
              (11,): [("bid", "word", 184)] * 9 + [("ask", "word", 184)] * 9,
              (12,): [("portfolio", "word", 136)] * 8,
              (13,): [("portfolio", "word", 136)] * 6, (17,): [("portfolio", "word", 136)]}
    for tags, handler in handlers.items():
        groups = handler["group_passes"]
        assert len(groups) == {(10,): 1, (12,): 2}.get(tags, 0)
        for pass_index, group in enumerate(groups):
            assert tuple(group[k] for k in ("account", "capacity", "size", "stride", "validate")) == (
                "market", 253, 472, 10808, pass_index == 0)
        lookups = handler["lookups"]
        assert len(lookups) == int(tags == (7,))
        if lookups:
            lookup, = lookups
            assert tuple(lookup[k] for k in ("account", "source", "tail", "capacity", "size")) == (
                "m", "portfolio", "markets", 248, 472)
            assert tuple(lookup["induction"][k] for k in ("count", "stride", "offset", "extent")) == (
                8, 96, 152, 904)
        observed = {}
        for load in handler["scalar_reads"]:
            account = load["account"]
            entries = observed.setdefault(account, [])
            kind = "prefix" if tags == (7,) and account == "m" else "guarded"
            if (tags == (10,) and 3 <= len(entries) <= 9
                    or tags == (12,) and 3 <= len(entries) <= 8):
                kind = "selected"
                proof = load["selection"]
                at = len(entries)-3
                offset = ([137, 184, 192, 200, 224] + ([208, 224] if tags == (10,) else [137]))[at]
                assert proof["origin"] == ("guard" if at < 5 else "remainder")
                assert tuple(proof[k] for k in ("count", "stride", "offset", "extent")) == (
                    8, 96, offset, 904), (tags, load)
            offsets = record_offsets.get((tags, account))
            if offsets is not None:
                offset = offsets[len(entries)]
                if offset is not None:
                    kind = "record"
                    proof = load["induction"]
                    assert tuple(proof[k] for k in ("count", "stride", "offset", "extent")) == (
                        8, 96, offset, 904), (tags, load)
            entries.append(load["width"])
            assert load["kind"] == kind, (tags, load)
        assert observed == reads.get(tags, {}), (tags, observed)
        sites = [(site["account"], site["kind"], site["header"]) for site in handler["sites"]]
        assert sites == writes.get(tags, []), (tags, sites)
    assert report["elf_sha256"] == ROOTBIT_SHA, (len(image), report["elf_sha256"])
    print(f"Rootbit {len(image)} bytes, SHA256 {ROOTBIT_SHA}, one lookup, "
          "three owned passes, 41 dynamic write sites and 93 scalar read sites checked")
    return image


def reference(path):
    # Reject other program revisions and padding. The pin covers the raw ELF.
    image = path.read_bytes()
    if len(image) != 255_712 or sha256(image).hexdigest() != LEAN_SHA:
        raise ValueError("expected the unpadded Lean Core ELF from percolator-lean 521fd3c")
    print(f"Lean {len(image)} bytes, SHA256 {LEAN_SHA}")
    return image


def cases(dex, pfl, owner, other, ctx, pid):
    # Only the first four bytes of an unused record must be zero.
    dirty = bytes(4) + bytes(1 + i % 255 for i in range(900))
    live = b"PFLO" + dirty[4:8] + bytes(dex) + bytes(owner) + dirty[72:]
    dex_data = b"PDEX" + bytes(range(76))
    new = Call(b"\x05", (dex, pfl, owner), (pfl, owner), (pfl,))
    assign = Call(b"\x16", (pfl, owner, ctx), (owner,), (pfl,))
    revoke = replace(assign, keys=(pfl, owner, Pubkey.default()))
    wrong = replace(assign, keys=(pfl, other, ctx), signed=(other,))

    def trial(name, calls, fail=None, *, data=dirty, exchange=dex_data,
              dex_owner=pid, pfl_owner=pid, create=False):
        return name, calls, fail, {
            dex: Account(DEPOSIT, exchange, dex_owner),
            pfl: None if create else Account(DEPOSIT, data, pfl_owner),
            owner: Account(DEPOSIT, b"", Pubkey.default()),
            other: Account(DEPOSIT, b"", Pubkey.default()),
            ctx: Account(DEPOSIT, b"independent context", other),
        }

    yield trial("initialize dirty", [new])
    yield trial("system allocation and initialization", [new], create=True)
    yield trial("initialize then assign", [new, assign])
    yield trial("initialize then assign and revoke", [new, assign, revoke])
    yield trial("repeat assignment", [assign, assign], data=live)
    yield trial("preserve every position", [assign], data=live)
    yield trial("zero key", [revoke], data=live)
    yield trial("context may sign", [replace(assign, signed=(owner, other),
                                           keys=(pfl, owner, other))], data=live)
    yield trial("wallet privileges merged", [new, replace(assign, signed=(), writable=())])
    yield trial("create then wrong owner", [new, wrong], 2, create=True)
    yield trial("roll back both writes", [new, assign, wrong], 2)
    yield trial("second initialization", [new, new], 1)
    yield trial("wrong owner", [wrong], 0, data=live)
    yield trial("wrong tag", [replace(assign, data=b"\xff")], 0, data=live)
    yield trial("DEX owner", [new], 0, dex_owner=other)
    yield trial("DEX marker", [new], 0, exchange=b"PDEx" + dex_data[4:])
    yield trial("short DEX", [new], 0, exchange=dex_data[:-1])
    yield trial("long DEX", [new], 0, exchange=dex_data + b"x")
    yield trial("initialized", [new], 0, data=live)
    yield trial("marker high byte", [new], 0, data=bytes(3) + b"x" + dirty[4:])
    yield trial("no portfolio signature", [replace(new, signed=(owner,))], 0)
    yield trial("unset marker", [assign], 0, data=bytes(4) + live[4:])
    # Corrupt each word independently, including the last byte of the public key.
    for offset in (40, 48, 56, 71):
        bad = bytearray(live)
        bad[offset] ^= 1
        yield trial(f"owner byte {offset}", [assign], 0, data=bytes(bad))
    for call, before in ((new, dirty), (assign, live)):
        key0, key1, key2 = call.keys
        for name, variant in (
            ("read only", replace(call, writable=())),
            ("unsigned owner", replace(call, signed=tuple(k for k in call.signed if k != owner))),
            ("short data", replace(call, data=b"")),
            ("long data", replace(call, data=call.data + b"x")),
            ("missing role", replace(call, keys=call.keys[:2])),
            ("extra role", replace(call, keys=call.keys + (other,))),
            ("alias 01", replace(call, keys=(key0, key0, key2))),
            ("alias 02", replace(call, keys=(key0, key1, key0))),
            ("alias 12", replace(call, keys=(key0, key1, key1))),
        ):
            yield trial(f"{call.data[0]} {name}", [variant], 0, data=before)
        yield trial(f"{call.data[0]} short", [call], 0, data=before[:-1])
        yield trial(f"{call.data[0]} long", [call], 0, data=before + b"x")
        yield trial(f"{call.data[0]} foreign", [call], 0, data=before, pfl_owner=other)


    market_key = Pubkey.new_unique()
    down = Call(b"\x0e", (market_key,), (), (market_key,))

    def market_trial(label, *, last=SLOT - 91, age=90, flag=0, marker=b"MKTP",
                     size=472, program=pid, calls=(down,), fail=0):
        body = bytearray(marker + bytes([flag]) + dirty[5:size])
        body[264:272] = age.to_bytes(8, "little")
        body[288:296] = last.to_bytes(8, "little")
        return label, calls, fail, {
            market_key: Account(DEPOSIT, bytes(body), program),
            pfl: Account(DEPOSIT, live, pid),
            owner: Account(DEPOSIT, b"", Pubkey.default()),
            other: Account(DEPOSIT, b"", Pubkey.default()),
        }

    yield market_trial("one slot stale", fail=None)
    yield market_trial("zero age stale", last=SLOT - 1, age=0, fail=None)
    yield market_trial("genesis price", last=0, age=SLOT - 1, fail=None)
    yield market_trial("age limit", last=SLOT - 90)
    yield market_trial("fresh", last=SLOT - 89)
    yield market_trial("current observation", last=SLOT, age=0)
    yield market_trial("future observation", last=SLOT + 1)
    yield market_trial("sum exceeds u64", last=10, age=2**64 - 1)
    yield market_trial("latest u64 slot", last=2**64 - 1)
    yield market_trial("already winding down", flag=1)
    yield market_trial("resolved", flag=2)
    yield market_trial("wrong market marker", marker=b"MKTA")
    yield market_trial("short market", size=471)
    yield market_trial("long market", size=473)
    yield market_trial("wrong market owner", program=other)
    yield market_trial("read only market", calls=[replace(down, writable=())])
    yield market_trial("missing market", calls=[replace(down, keys=())])
    yield market_trial("extra market key", calls=[replace(down, keys=(market_key, other))])
    yield market_trial("long wind down", calls=[replace(down, data=b"\x0e\x00")])
    yield market_trial("duplicate transition", calls=[down, down], fail=1)
    yield market_trial("rollback market on wrong trader", calls=[down, wrong], fail=1)


def replay(name, calls, failure, initial, pid, wallets, payer, pfl, images, *, gap=None):
    create = pfl in initial and initial[pfl] is None
    instructions = []
    if create:
        instructions.append(create_account(dict(from_pubkey=payer, to_pubkey=pfl,
                                                lamports=DEPOSIT, space=904, owner=pid)))
    for call in calls:
        metas = [AccountMeta(k, k in call.signed, k in call.writable) for k in call.keys]
        instructions.append(Instruction(pid, call.data, metas))
    signers = {m.pubkey for ix in instructions for m in ix.accounts if m.is_signer}
    signers.add(payer)
    tx = None
    receipts = []
    for program_kind, image in zip(("Rootbit", "Lean"), images, strict=True):
        vm = LiteSVM()
        vm.warp_to_slot(SLOT)
        vm.add_program(pid, image)
        vm.airdrop(payer, 10**9)
        for key, record in initial.items():
            if record is not None:
                vm.set_account(key, record)
        watched = set(initial) | {k for call in calls for k in call.keys}
        start = {k: vm.get_account(k) for k in watched}
        created = (pfl, Account(DEPOSIT, bytes(904), pid)) if create else None
        index, after, expected_events, expected_transfers = expected(calls, start, pid, SLOT, created)
        assert index == failure, (name, index, failure)
        if tx is None:
            tx = Transaction.new_signed_with_payer(instructions, payer,
                                                   [wallets[k] for k in signers],
                                                   vm.latest_blockhash())
        result = vm.send_transaction(tx)
        failed = isinstance(result, FailedTransactionMetadata)
        assert failed == (failure is not None), (name, result)
        meta = result.meta() if failed else result
        err = result.err() if failed else None
        if failed:
            assert isinstance(err, TransactionErrorInstructionError), (name, err)
            assert err.index == failure, (name, err)
        events = [line for line in meta.logs() if line.startswith("Program log:")]
        assert events == expected_events, (name, program_kind, events, expected_events)
        keys = tx.message.account_keys
        transfers = []
        for outer, inner in enumerate(meta.inner_instructions()):
            for entry in inner:
                ins = entry.instruction()
                assert entry.stack_height() == 2, (name, entry)
                transfers.append((outer, keys[ins.program_id_index],
                                  tuple(keys[i] for i in ins.accounts), bytes(ins.data)))
        assert transfers == expected_transfers, (name, program_kind, transfers, expected_transfers)
        for key, account in after.items():
            observed = vm.get_account(key)
            assert observed == account, (name, key, observed, account)
        spent = DEPOSIT if create and not failed else 0
        assert vm.get_account(payer).lamports == 10**9 - spent - meta.fee(), name
        receipts.append((meta.fee(), err, meta.return_data(), meta.compute_units_consumed()))
    rootbit, lean = receipts
    if gap is not None:
        # The frozen compiler profile rejects a read-only account at entry.
        # Lean reaches the VM's CPI checks instead. Assert both exact statuses.
        # An absent fixed record also fails the length check before ownership.
        root_status, lean_status = {
            "readonly": (InstructionErrorCustom(4), InstructionErrorFieldless.PrivilegeEscalation),
            "absent": (InstructionErrorFieldless.InvalidAccountData, InstructionErrorFieldless.IllegalOwner),
        }[gap]
        assert rootbit[1] == TransactionErrorInstructionError(0, root_status), (name, rootbit)
        assert lean[1] == TransactionErrorInstructionError(0, lean_status), (name, lean)
        assert (rootbit[0], rootbit[2]) == (lean[0], lean[2]), (name, rootbit, lean)
    else:
        assert rootbit[:3] == lean[:3], (name, rootbit, lean)
    return rootbit[3], lean[3]


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-elf", type=Path, required=True)
    args = parser.parse_args()
    check_invariants()
    images = [compile_core(), reference(args.lean_elf)]
    run_sample(images)


def run_sample(images, *, strict=False, limits=trade_limits, peer="Lean"):
    if peer == "Lean":
        assert sha256(images[1]).hexdigest() == LEAN_SHA
    elif peer != "Rootbit field ranges":
        raise ValueError("unknown comparison")
    wallets = {k.pubkey(): k for k in (Keypair() for _ in range(6))}
    payer, dex, pfl, owner, other, ctx = wallets
    program = Pubkey.new_unique()
    commits = rejects = 0
    print(f"Successful transactions, CU by implementation (Rootbit, {peer})")
    histories = list(cases(dex, pfl, owner, other, ctx, program))
    histories.extend(market_cases(dex, pfl, owner, other, ctx, program, DEPOSIT, SLOT))
    collateral = list(market_cases(dex, pfl, owner, other, ctx, program, DEPOSIT, SLOT, no_markets=True))
    histories.extend(collateral)
    exact, = (case for case in collateral if case[0] == "collateral exact margin")
    histories.extend(active_cases(exact, ctx, other, program, DEPOSIT, SLOT))
    histories.extend(position_cases(dex, ctx, pfl, program, DEPOSIT, SLOT))
    args = (dex, ctx, pfl, owner, other, program, DEPOSIT, SLOT)
    trades = list(trade_cases(*args))
    opening, = (case for case in trades if case[0] == "trade open")
    suites = [
        ("Markets and portfolios", list(histories)),
        ("Oracle", price_cases(dex, ctx, owner, other, program, DEPOSIT, SLOT)),
        ("Refresh", refresh_cases(*args)),
        ("Direct trade subset", trades),
        ("Linked histories", linked_cases(opening, SLOT)),
        ("Liquidation and recovery", liquidation_cases(*args)),
        ("Direct trade arity and paired markets", paired_cases(opening, SLOT)),
    ]
    histories = []
    rows = []
    rejected = []
    for label, suite in suites:
        costs = []
        failed_costs = []
        for name, calls, fail, state in suite:
            histories.append((name, calls, fail, state))
            observations = replay(name, calls, fail, state, program, wallets, payer, pfl, images)
            if fail is None:
                commits += 1
                print(name, *observations)
                costs.append(observations)
            else:
                rejects += 1
                failed_costs.append(observations)
        assert costs and failed_costs, label
        rejected.append((label, len(failed_costs), sum(a < b for a, b in failed_costs),
                         sum(a for a, _ in failed_costs), sum(b for _, b in failed_costs)))
        rows.append((label, len(costs), sum(a < b for a, b in costs),
                     sum(a for a, _ in costs), sum(b for _, b in costs)))
    assert (commits, rejects) == (393, 457), (commits, rejects)
    print("\n## Signed successful histories\n")
    print(f"| Workload | Cases | Rootbit lower | Rootbit CU | {peer} CU |")
    print("|---|---:|---:|---:|---:|")
    totals = tuple(map(sum, zip(*(row[1:] for row in rows))))
    for row in rows + [("All accepted", *totals)]:
        print("| " + " | ".join(map(str, row)) + " |")
    print("\n## Signed rollbacks with matching errors\n")
    print(f"| Workload | Cases | Rootbit lower | Rootbit CU | {peer} CU |")
    print("|---|---:|---:|---:|---:|")
    totals = tuple(map(sum, zip(*(row[1:] for row in rejected))))
    for row in rejected + [("All rejected", *totals)]:
        print("| " + " | ".join(map(str, row)) + " |")
    print()
    print(f"{commits} commits, {rejects} rollbacks against the independent acceptance/state model")
    print(f"{peer} matched outcomes, accounts, fees, return data and errors in this sample")
    print("Exact application logs and SPL transfer instructions matched, including rollback traces")
    limits(images, wallets, program, DEPOSIT, SLOT)
    gaps = list(error_gaps(histories))
    assert sorted(row[0] for row in gaps) == ["absent"] * 22 + ["readonly"] * 14
    for gap, name, calls, state in gaps:
        probe = None if strict else gap
        replay(name, calls, 0, state, program, wallets, payer, pfl, images, gap=probe)
    if strict:
        print(f"22 absent records and 14 read-only accounts match {peer} error and rollback.")
        return
    print("Separate differences: 14 read-only transfer accounts reject with Rootbit Custom(4) "
          "versus Lean PrivilegeEscalation. 22 absent fixed records reject with Rootbit "
          "InvalidAccountData versus Lean IllegalOwner. No CPI transfer, event or account change.")


if __name__ == "__main__":
    main()
