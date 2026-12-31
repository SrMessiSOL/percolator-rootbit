"""Observe the candidate's closed-world signed LiteSVM replay.

The unit here is one whole signed transaction, including multi-instruction
commits and aborted prefixes. Assertions apply to this fixture, not arbitrary
chains or intermediate states between two instructions. Layouts follow
abe5eed Audit/{Accounts,Never,ExactCounts,Resolve}, independently of lowering.
"""
from collections import Counter
from hashlib import sha256
import json

from history_promises import require, word


PAY_IN = {6: 104, 8: 368, 24: 392}
PAY_OUT = {7: (40, 104), 9: (112, 368), 21: (80, 400), 25: (144, 392)}
POTS = (PAY_OUT[9], PAY_OUT[21], PAY_OUT[25])


def digest(accounts):
    # Missing keys and keys not yet watched both denote absent accounts.
    # New addresses enter the fixture when the fourth market is created.
    rows = sorted((str(k), sha256(bytes(a)).hexdigest())
                  for k, a in accounts.items() if a is not None)
    return sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()


def positions(data):
    return [data[i:i + 96] for i in range(136, 904, 96) if data[i]]


def owed(data):
    if not data:
        return 0
    offsets = (104, 112) if data[:4] == b"PFLO" else (360, 368, 392, 400)
    return sum(word(data, at) for at in offsets)


def snapshot(accounts, program, dex, vault, mint, token):
    """Read the actual accounts. The first pre-state has no DEX or vault."""
    records = {}
    supply = word(accounts[mint].data, 36)
    tokens = 0
    for key, account in accounts.items():
        if account is None:
            continue
        data = account.data
        if account.owner == token and key != mint:
            require(len(data) == 165 and data[:32] == bytes(mint), "unexpected token account")
            tokens += word(data, 64)
        if account.owner == program and key != dex:
            require(accounts[dex] is not None and accounts[dex].owner == program
                    and accounts[dex].data[:4] == b"PDEX", "missing DEX")
            require((len(data) == 904 and data[:4] == b"PFLO" and data[8:40] == bytes(dex))
                    or (len(data) == 472 and data[:4] == b"MKTP" and data[16:48] == bytes(dex)),
                    "record does not belong to fixture DEX")
            records[key] = data
    require(accounts[mint].owner == token and tokens == supply, "mint supply vs balances")
    balance = word(accounts[vault].data, 64) if accounts[vault] else 0
    paid = sum(map(owed, records.values()))
    require(paid <= balance, "uncovered records")

    # Exact.Counted is equality for both raw units and non-flat leg count.
    # Unpaid PnL is not a fourth equality in this predicate.
    counts = {(word(m, 8), bytes(k)): [0, 0, 0]
              for k, m in records.items() if m[:4] == b"MKTP"}
    for data in records.values():
        if data[:4] != b"PFLO":
            continue
        for leg in positions(data):
            key = word(leg, 8), bytes(leg[16:48])
            require(key in counts and leg[1] in (0, 1, 2), "position identity")
            if leg[1]:
                counts[key][leg[1] - 1] += word(leg, 48)
                counts[key][2] += 1
    resolved = 0
    for key, m in records.items():
        if m[:4] != b"MKTP":
            continue
        require(counts[word(m, 8), bytes(key)] == [word(m, i) for i in (336, 344, 352)],
                "Exact.Counted")
        if m[4] == 2:
            num, den = word(m, 408), word(m, 416)
            require(num <= den and word(m, 376) * num <= word(m, 360) * den, "Resolve.Covered")
            resolved += 1
    return records, balance, paid, len(counts), resolved


def signed_away(old, new, signed):
    """Never.signedAway uses pre-state authorities and truncated subtraction."""
    if old[:4] == b"PFLO":
        return max(0, owed(old) - owed(new)) if old[40:72] in signed else 0
    return sum(max(0, word(old, pot) - (word(new, pot) if new else 0))
               for auth, pot in POTS if old[auth:auth + 32] in signed)


def frame(old, new, signed, declining, before, calls, routes):
    """Check surviving identities, unsigned retirement and position consent."""
    public = matched = 0
    for key, data in old.items():
        after = new.get(key)
        if data[:4] == b"MKTP":
            if not after:
                # The first three markets resolve and retire in one message.
                require((26, key) in routes and (data[4] == 2 or
                        (data[4] == 1 and (16, key) in routes)) and not owed(data)
                        and not word(data, 352) and not word(data, 376), "market retirement")
                continue
            require(data[:4] == after[:4] and data[6:280] == after[6:280]
                    and data[464:] == after[464:] and data[4] <= after[4] <= 2,
                    "market rules, identity or status")
            if data[280:296] != after[280:296] or data[304:320] != after[304:320]:
                require((4, key) in routes and data[4] == 0 and data[48:80] in signed,
                        "unsigned price update")
            continue
        owner = data[40:72]
        if not after:
            if owner not in signed:
                require((27, key) in routes and int.from_bytes(data[4:8], "little") == 1
                        and not any(data[104:136]) and not positions(data),
                        "unsigned closure of nonempty portfolio")
                public += 1
            else:
                require((19, key) in routes, "unexpected signed portfolio closure")
            continue
        require(data[:4] == after[:4] and data[8:72] == after[8:72], "portfolio identity")
        if owner in signed:
            continue
        require(data[72:104] == after[72:104] and (not declining or owed(data) <= owed(after)),
                "unsigned matcher change or withdrawal")
        previous = {(l[8:48], l[1]): word(l, 48) for l in positions(data)}
        if any(l[1] and word(l, 48) > previous.get((l[8:48], l[1]), -1) for l in positions(after)):
            context = data[72:104]
            require(any(any(context) and bytes(k) == context and before[k].owner == program
                        for _, program, keys, _ in calls for k in keys), "missing matcher consent")
            matched += 1
    return public, matched


def payments(instructions, calls, program, mint, vault, token, old, new, signed, decimals):
    """Pair each transfer with its actual outer instruction and CPI operands.

    Each paid field occurs once per message. New or closed portfolios count
    as zero on the absent side. A zero reward request takes the old pot.
    """
    expected = []
    touched = set()
    incoming = outgoing = 0
    for index, ix in enumerate(instructions):
        if ix.program_id != program:
            continue
        op = ix.data[0]
        if op not in PAY_IN and op not in PAY_OUT:
            continue
        _, key, actor, external, quote, safe, spl = (meta.pubkey for meta in ix.accounts[:7])
        require((quote, safe, spl) == (mint, vault, token) and bytes(actor) in signed,
                "transfer signer or token roles")
        qty = word(ix.data, 1)
        if op in PAY_IN:
            pot = PAY_IN[op]
            keys = (external, mint, vault, actor)
            incoming += qty
        else:
            at, pot = PAY_OUT[op]
            require(old[key][at:at + 32] == bytes(actor), "wrong pre-state withdrawal authority")
            if op == 21 and qty == 0:
                qty = word(old[key], pot)
            keys = (vault, mint, external, vault)
            outgoing += qty
        require(qty > 0, "zero transfer")
        require((key, pot) not in touched, "repeated transfer field")
        touched.add((key, pot))
        prior = word(old[key], pot) if key in old else 0
        final = word(new[key], pot) if key in new else 0
        require(final - prior == (qty if op in PAY_IN else -qty), "transfer charged to wrong field")
        expected.append((index, keys, bytes([12]) + qty.to_bytes(8, "little") + bytes([decimals])))
    actual = [(index, keys, data) for index, callee, keys, data in calls
              if callee == token and data[0] == 12]
    require(actual == expected, "transfer request vs TransferChecked receipts")
    return incoming, outgoing, len(expected)


def observe(name, tx, instructions, before, after, calls, failure, *,
            program, payer, dex, vault, mint, token):
    tx.verify()
    message = tx.message
    signed = {bytes(k) for k in message.account_keys[:message.header.num_required_signatures]}
    for ix, compiled in zip(instructions, message.instructions, strict=True):
        require(message.account_keys[compiled.program_id_index] == ix.program_id
                and bytes(compiled.data) == bytes(ix.data)
                and [message.account_keys[i] for i in compiled.accounts] == [a.pubkey for a in ix.accounts],
                "signed message differs from instruction list")
    core = [ix for ix in instructions if ix.program_id == program]
    metas = {a.pubkey for ix in core for a in ix.accounts}
    writable = {a.pubkey for ix in instructions for a in ix.accounts if a.is_writable}
    routes = {(ix.data[0], ix.accounts[0].pubkey) for ix in core}
    require(before.keys() == after.keys() and before[mint] == after[mint], "mint or fixture changed")
    require(all(before[k] == after[k] for k in before if k != payer and
                (failure is not None or k not in writable)), "rollback or read-only frame")
    (old, v, p, _, _), (new, v1, p1, markets, resolved) = (
        snapshot(s, program, dex, vault, mint, token) for s in (before, after))
    require(all(old.get(k) == new.get(k) for k in (old.keys() | new.keys()) - metas),
            "unmentioned record changed")
    if before[dex]:
        a, b = before[dex].data, after[dex].data
        require(a[:72] == b[:72] and word(a, 72) <= word(b, 72), "DEX identity or sequence")
        for k in new.keys() - old.keys():
            if new[k][:4] == b"MKTP":
                require(word(a, 72) <= word(new[k], 8) < word(b, 72), "market number reuse")
    incoming = outgoing = transfers = 0
    if failure is None:
        incoming, outgoing, transfers = payments(instructions, calls, program, mint, vault, token,
                                                old, new, signed, before[mint].data[44])
    require(v1 - v == incoming - outgoing == p1 - p, "vault, token CPI or record delta")
    allowance = sum(signed_away(old[k], new.get(k), signed) for k in metas & old.keys())
    require(outgoing <= allowance, "withdrawal exceeds signed decreases")
    public, matched = frame(old, new, signed, v1 < v, before, calls, routes)
    return dict(name=name, tx_sha256=sha256(bytes(tx)).hexdigest(), selectors=[ix.data[0] for ix in core],
                rollback=failure is not None, failure_instruction=failure, signers=sorted(k.hex() for k in signed),
                pre_sha256=digest(before), post_sha256=digest(after),
                owed_before=p, owed_after=p1, vault_before=v, vault_after=v1,
                incoming=incoming, outgoing=outgoing, transfers=transfers, signed_away=allowance,
                unsigned_closures=public, matcher_consents=matched, markets=markets, resolved=resolved)


def report(steps, build, lean_sha256):
    totals = Counter()
    covered = set()
    for index, step in enumerate(steps, 1):
        require(step["index"] == index, "ledger order")
        if index > 1:
            require(steps[index - 2]["post_sha256"] == step["pre_sha256"], "discontinuous ledger")
        if not step["rollback"]:
            covered.update(step["selectors"])
        for key in ("incoming", "outgoing", "transfers", "signed_away", "unsigned_closures",
                    "matcher_consents", "markets", "resolved"):
            totals[key] += step[key]
        totals["rollbacks" if step["rollback"] else "commits"] += 1
        require(totals["incoming"] - totals["outgoing"] == step["vault_after"] == step["owed_after"]
                and totals["outgoing"] <= totals["signed_away"], "cumulative ledger")
    require(sorted(covered) == build["generated"] and totals["commits"] == 82 and totals["rollbacks"] == 5,
            "incomplete candidate history")
    require(totals["incoming"] == totals["outgoing"] == 17_280 and totals["transfers"] == 16
            and totals["unsigned_closures"] == 1 and totals["matcher_consents"] > 0
            and totals["resolved"] > 0, "missing economic witness")
    summary = dict(transactions=len(steps), market_observations=totals.pop("markets"),
                   resolved_observations=totals.pop("resolved"), **totals)
    print("Signed transaction ledger", summary, flush=True)
    return dict(reference=build["reference"], compiler=build["compiler"], reference_sha256=lean_sha256,
                elf_sha256=build["elf_sha256"], selectors=sorted(covered), formal_equivalence=False,
                scope=__doc__, summary=summary, transactions=steps)
