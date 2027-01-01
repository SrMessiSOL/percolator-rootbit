"""Current selector 6/8/24 obligations at the decoded Rootbit source boundary.

OnlyIf and the pre-CPI part of Works use a symbolic loader. Source/vault
writability is deferred to the runtime by generated_policy. SPL response
semantics and the transaction setup are external to the source language.
The state in TokensArrive is the commit before zero-lamport cleanup.
"""
from hashlib import sha256
import json
from pathlib import Path

import z3 as z

from generated_policy import plan
from source_credit import Credit, SPL, TARGET, promises, prove, require, witness


# Serialized public keys are modeled as 32-byte unsigned integers. Only
# equality is observable. The token account participates in alias checks.
def public_key(text):
    n = 0
    for c in text:
        n = 58*n + "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".index(c)
    return n


TOKEN = public_key(SPL)


def check(project, source, op, policy):
    from rootbit_observations import observations
    p = Credit(source)
    expected, effects = promises(p, op, current=True)
    prefix = f"PayIn {op} "
    tag, amount = p.ix[0, 1], p.ix[1, 8]
    qty = p.payload[1]
    key = {role: data["key"] for role, data in p.meta.items()}

    # Credit's historical runner assumed its first six accounts distinct.
    # Restore all their aliases here. The seventh account is the SPL callee.
    old = z.Distinct(*key.values())
    require(sum(item.eq(old) for item in p.domain) == 1, "unexpected legacy PayIn domain")
    p.domain = [item for item in p.domain if not item.eq(old)]
    key["spl"] = p.symbol("spl.key", 32)
    count, size = z.Ints("account_count input_length")
    pid = p.symbol("program", 32)
    length = {r: p.symbol(r+".size", 8) for r in key if r != "dex"}
    length["dex"] = p.dex_len
    owner = {r: p.symbol(r+".owner", 32) for r in key}
    writable = {r: z.Bool(r+".writable") for r in key}
    lamports = {r: data["lamports"] for r, data in p.meta.items()}

    # Match the declared layout and current link policy. No distinctness,
    # size, ownership, target, signature or writable fact goes in the domain.
    deferred = policy["runtime_cpi_writes"][source]
    require(set(deferred) == {"source", "vault"} and source in policy["trailing_inputs"],
            "unexpected PayIn loader policy")
    width = max(start + n for start, n in p.ix)
    guards = {
        "account count": count == len(p.roles) + 1,
        "short data": size >= width,
        "alias": z.And(*(a != b for i, a in enumerate(key.values()) for b in list(key.values())[:i])),
        "token program": key["spl"] == TOKEN,
    }
    for role, flags, declared in p.roles:
        if "owned" in flags:
            guards[role+" owner"] = owner[role] == pid
        if declared:
            guards[role+" size"] = length[role] == declared
        if "mut" in flags and role not in deferred:
            guards[role+" writable"] = writable[role]
    runtime = {r+" writable": writable[r] for r in deferred}
    pre = z.And(p.ok, *guards.values())
    reaches = z.And(pre, *runtime.values())
    distinct = z.Distinct(*key.values())
    allowed = z.And(expected, count == 7, distinct, size >= 9,
                    writable["goal"], writable["source"], writable["vault"],
                    owner["dex"] == pid, owner["goal"] == pid,
                    length["goal"] == (904 if op == 6 else 472), key["spl"] == TOKEN)
    # LocalTxSetup belongs to the external runtime model.
    setup = z.Bool("local_tx_setup")

    # A single TransferChecked, in the order recorded by Payment.PaysIn.
    # Prove the entire request before using any property of SPL's answer.
    domain = z.And(*p.domain, size >= 0, count >= 0, tag == op)
    prove(prefix+"ExactlyThisManyAccounts", z.And(domain, pre), count == 7)
    prove(prefix+"OnlyIf", z.And(domain, reaches), allowed)
    prove(prefix+"PaysIn", z.And(domain, pre), effects["PaysIn"])
    prove(prefix+"source admits Allowed", z.And(domain, allowed), reaches)

    # Credit accepts only goal field stores. Its slices partition the entire
    # goal, including 8 positions, and preserve the account envelope.
    goal = p.after
    takes = z.And(owner["goal"] == pid, lamports["goal"] > 0,
                  length["goal"] == (904 if op == 6 else 472),
                  goal["goal", 0, 4] == int.from_bytes(b"PFLO" if op == 6 else b"MKTP", "little"),
                  goal["goal", 8 if op == 6 else 16, 32] == key["dex"],
                  True if op == 6 else z.Or(goal["goal", 4, 1] == 0, goal["goal", 4, 1] == 1))
    prove(prefix+"GoalGetsIt", z.And(domain, reaches),
          z.And(effects["GoalGetsIt"], effects["frame"], takes,
                effects.get("clears entire bankruptcy flag", True)))
    writes = {loc[0] for _, loc in p.stores} | {
        m[6:-1] for m in p.metas if m.startswith("write(")}
    require(writes == {"goal", "source", "vault"}, "unexpected account write footprint")

    # The following fields describe arbitrary old accounts. SplTransferFacts
    # (sufficient for Works) is narrower than successful Transferred.
    src, dst = (p.symbol(r+".amount", 8) for r in ("source","vault"))
    src_mint, dst_mint = (p.symbol(r+".mint", 32) for r in ("source","vault"))
    native, dst_native = (p.symbol(r+".native", 4) for r in ("source","vault"))
    authority, delegate = (p.symbol("source."+r, 32) for r in ("authority","delegate"))
    option = p.symbol("source.delegateOpt", 4)
    allowance = p.symbol("source.allowance", 8)
    mint_decimals = p.symbol("mint.decimals", 1)
    mint_init = p.symbol("mint.init", 1)
    src_state, dst_state = (p.symbol(r+".state", 1) for r in ("source","vault"))
    executable = z.Bools("source_executable vault_executable")
    token_accounts = z.And(owner["source"] == TOKEN, owner["vault"] == TOKEN,
                           length["source"] == 165, length["vault"] == 165,
                           src_mint == key["mint"], dst_mint == key["mint"])
    owned = authority == key["payer"]
    delegated = z.And(option == 1, delegate == key["payer"])
    ready = z.And(token_accounts, owner["mint"] == TOKEN, length["mint"] == 82,
                  mint_init == 1, mint_decimals == p.dex[5, 1], src_state == 1, dst_state == 1,
                  native == 0, dst_native == 0, owned, z.Not(delegated),
                  src >= amount, dst + amount < 2**64, z.Not(z.Or(*executable)))
    domain = z.And(*p.domain, count >= 0, size >= 0, tag == op)
    # External guarantee: a properly set up call with ready tokens succeeds.
    # Leave all other responses open, including a valid delegate payment.
    returned = z.Bool("spl_accepted")
    ok = z.And(reaches, returned)
    guarantee = z.Implies(z.And(reaches, effects["PaysIn"], setup, ready), returned)
    prove(prefix+"Works under SPL guarantee", z.And(domain, allowed, setup, ready, guarantee), ok)

    # Apply the successful SPL response to the observed operands. Keep the
    # authority choice open and quantify arbitrary data bytes outside the
    # possible writes. No FundedTransfer or TokensReady premise here.
    i = z.Int("observed_byte")
    before, after = {}, {}
    for role in ("source", "vault"):
        before[role] = p.symbol(role+".oldByte", 1)
        after[role] = p.symbol(role+".newByte", 1)
    wrapped = native != 0
    src_sol, dst_sol = lamports["source"], lamports["vault"]
    shift = z.If(wrapped, qty, 0)
    out, received = (p.symbol(r+".balancePost", 8) for r in ("source", "vault"))
    paid_sol, got_sol = (p.symbol(r+".lamportsPost", 8) for r in ("source", "vault"))
    post_owner = {r: p.symbol(r+".ownerPost", 32) for r in ("source", "vault")}
    post_len = {r: p.symbol(r+".sizePost", 8) for r in ("source", "vault")}
    response = z.And(token_accounts,
                     z.Or(owned, z.And(delegated, allowance >= qty)),
                     out == src - qty, received == dst + qty,
                     paid_sol == src_sol - shift, got_sol == dst_sol + shift,
                     *(post_owner[r] == TOKEN for r in post_owner),
                     *(post_len[r] == 165 for r in post_len),
                     z.Implies(dst_native == 0, got_sol == dst_sol),
                     z.Implies(after["source"] != before["source"],
                               z.And(i >= 64, z.Or(i < 72, z.And(option != 0, i < 129)))),
                     z.Implies(after["vault"] != before["vault"], z.And(i >= 64, i < 72)))
    committed = z.And(*p.domain, tag == op, count >= 0, size >= 0, i >= 0, ok, response)

    def only_bytes(role, end):
        return z.And(post_owner[role] == owner[role], post_len[role] == length[role],
                     z.Implies(z.Or(i < 64, i >= end), after[role] == before[role]))

    target = ("goal", TARGET[op], 8)
    delta = p.after[target] - p.before[target]
    transferred = z.And(
        src_mint == p.dex[8,32], dst_mint == p.dex[8,32],
        z.Or(owned, z.And(delegated, amount <= allowance)),
        out + amount == src, received == dst + amount, received - dst == delta,
        only_bytes("source", 129), z.Implies(option == 0, only_bytes("source", 72)),
        only_bytes("vault", 72), z.Implies(dst_native == 0, got_sol == dst_sol),
        z.Implies(wrapped, z.And(paid_sol + amount == src_sol, got_sol == dst_sol + amount)),
        z.Implies(native == 0, z.And(paid_sol == src_sol, got_sol == dst_sol)))
    prove(prefix+"TokensArrive at commit under SPL semantics", committed, transferred)

    # Compare refusals and admissions on three stages of the same call.
    # No output is used to decide admission. Even with an arbitrary SPL
    # return, a successful token transfer must fit both amount fields.
    # This projection follows from the existing SPL response contract.
    room = z.And(qty <= src, dst + qty < 2**64)
    prove(prefix+"SPL amount bounds", committed, room)
    phase = z.Int("payin_phase")
    at_commit = phase == 2
    inputs = z.And(domain, phase >= 0, phase <= 2,
                   z.Implies(z.And(at_commit, reaches, returned), room))
    admitted = z.If(phase == 0, pre, z.If(phase == 1, reaches, ok))
    observed = z.And(inputs, admitted, z.Implies(at_commit, committed))

    # The symbolic loader's count and length are unbounded naturals. Its
    # only tests are == 7 and >= 9, preserved by saturating at the word max.
    def length_word(n):
        return z.If(n < 2**64, n, 2**64 - 1)

    def bit(value):
        return z.If(value, 1, 0)

    fields = {
        "tag": tag, "amount": amount, "at_cpi": bit(phase >= 1),
        "commit": bit(at_commit), "spl_result": bit(returned),
        "accounts": length_word(count), "data_size": length_word(size),
        "payer_signed": bit(p.signed), "goal_write": bit(writable["goal"]),
        "source_write": bit(writable["source"]), "vault_write": bit(writable["vault"]),
        "pid": pid, "dex_key": key["dex"], "source_key": key["source"],
        "mint_key": key["mint"], "vault_key": key["vault"], "spl_key": key["spl"],
        "classic": z.IntVal(TOKEN), "dex_owner": owner["dex"], "goal_owner": owner["goal"],
        "dex_size": length["dex"], "goal_size": length["goal"],
        "dex_sol": lamports["dex"], "goal_sol": lamports["goal"],
        "source_sol": src_sol, "vault_sol": dst_sol,
        "dex_magic": p.dex[0, 4], "goal_magic": p.before["goal", 0, 4],
        "goal_dex": p.before["goal", 8 if op == 6 else 16, 32],
        "stored_mint": p.dex[8, 32], "stored_vault": p.dex[40, 32],
        "status": z.IntVal(0) if op == 6 else p.before["goal", 4, 1],
        "balances.recorded": p.before[target], "balances.paid_from": src,
        "balances.vault": dst, "balances.key": key["goal"], "payer.key": key["payer"]}
    contract = observations(project, "payin", 4, fields,
        {"balances.recorded": p.after[target], "balances.paid_from": z.If(at_commit, out, src),
         "balances.vault": z.If(at_commit, received, dst)},
        "payer", observed, prefix.strip(), admission=(inputs, admitted))

    # Each refusal phase has a witness. Before the CPI, a low token
    # balance alone must not reject the request.
    witness(z.And(inputs, phase == 0, z.Not(p.signed), z.Not(admitted),
                  z.substitute(pre, (p.signed, z.BoolVal(True)))), prefix+"unsigned refusal")
    witness(z.And(inputs, phase == 0, admitted, src < qty), prefix+"request before funds check")
    witness(z.And(inputs, phase == 1, pre, z.Not(writable["source"]), z.Not(admitted)),
            prefix+"deferred write refusal")
    witness(z.And(inputs, phase == 2, reaches, z.Not(returned), z.Not(admitted)),
            prefix+"SPL refusal")

    # Same call, state, keys and instruction. Only the payer's signature
    # changes between the singleton signer list and the empty one.
    unsigned = z.substitute(reaches, (p.signed, z.BoolVal(False)))
    funded = z.And(src_sol > 0, dst_sol > 0, z.Implies(wrapped, amount < src_sol))
    witness(z.And(committed, allowed, ready, setup, funded, p.signed, z.Not(unsigned),
                  size == 9, amount == 1), prefix+"Shown")
    witness(z.And(committed, delegated, z.Not(owned), amount == allowance, size == 10),
            prefix+"delegate and trailing data")
    witness(z.And(committed, native == 1, dst_native == 1, src_sol == amount, paid_sol == 0),
            prefix+"native response before cleanup")

    # A transfer of the wrong amount can no longer justify TokensArrive.
    wrong = z.substitute(response, (qty, qty + 1))
    witness(z.And(*p.domain, domain, ok, wrong, amount == 1, i >= 0, z.Not(transferred)),
            prefix+"MUTATION REJECTED incorrect SPL amount")

    # Counterexamples for a dropped declaration or deferred write check.
    checks = guards | runtime
    for name, check_guard in checks.items():
        others = [g for label, g in checks.items() if label != name]
        witness(z.And(domain, p.ok, *others, z.Not(check_guard), z.Not(allowed)),
                prefix+"MUTATION REJECTED missing "+name)
    return {"contract": contract,
            "admission_phases": ["before runtime writes", "at SPL invocation", "at SPL commit"],
            "only_if": "seven distinct roles and decoded guards",
            "works": "conditional on LocalTxSetup, SplTransferFacts and SPL success guarantee",
            "goal_gets_it": "record, positions and unchanged account envelope",
            "nothing_else_changes": sorted(writes),
            "tokens_arrive": "conditional on SPL response semantics at commit",
            "witnesses": ["Shown", "delegate with trailing data", "native at zero lamports",
                          "unsigned refusal", "request before funds check",
                          "deferred write refusal", "SPL refusal"],
            "removed_guard_controls": sorted(checks)}


def verify(project: Path):
    """Called by current_source after verifying the current project and compiler."""
    meta = json.loads((project/"build.json").read_bytes())
    inv = json.loads((project/"inventory.json").read_bytes())
    outputs = {row["output"] for row in inv["selectors"].values()}
    require(all(Path(name).name == name for name in outputs), "unexpected source path")
    sources = {name: (project/name).read_bytes().decode("utf8") for name in outputs}
    routes, policy = plan(inv, sources)
    handlers = dict(routes)
    report = {}
    for op, name in ((6, "deposit_collateral.root"), (8, "deposit_pot.root"), (24, "deposit_pot.root")):
        row = inv["selectors"][str(op)]
        digest = sha256(handlers[op].encode("utf8")).hexdigest()
        require(row["output"] == name and not row["linked_only"] and row["generated"]
                and digest == row["source_sha256"] == meta["bindings"][str(op)]["source"],
                "unbound PayIn source")
        report[str(op)] = dict(source_sha256=digest, **check(project, handlers[op], op, policy))
    return dict(reference=meta["reference"], selectors=report, formal_equivalence=False,
                scope="PayIn admission and refusal with symbolic loader, deferred writes and SPL commit",
                limitations=["loader and CPI write enforcement are modeled, not verified against the runtime",
                             "classic SPL response and unrelated account preservation are external contracts",
                             "no compiler, linked ELF, transaction execution or reachability proof"])
