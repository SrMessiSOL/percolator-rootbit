"""Local Never.RecordsFollowTheVault obligations for be20f92.

For each successful payment interpret the generated record stores and
TransferChecked payload. Choose mine = [the credited or debited record].
The DEX under consideration is arbitrary. A payment of another DEX can
increase its vault without increasing any of its records. The other cases
are classified separately; see record_conservation_premises for handlers
whose internal redistribution is checked in separate reports.

Assume the declared ABI, disjoint roles, ownership and record sizes, the
usual source and storage semantics, isolation of Core data, OnlyItSigns,
distinct live DEX vaults, self-authorized non-native vaults with no delegate,
and successful classic SPL/PDA effects. No proof of reachability, arbitrary
matcher behavior, external programs, compilation or EntryStep. Assume
rollback and that outside steps preserve Core records and cannot debit
this vault. All totals use natural numbers without a u64 sum assumption.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import MAX, prove, require, words
from current_core import CURRENT_COMPILER, TAGS, UPSTREAM, verify_image
from current_resolve import Resolve
from current_signers import DEBITS, footprint, fresh_vault
from rootbit_observations import observations
from source_credit import Credit, TARGET, promises as pay_in
from source_lookup import parse
from source_market import CheckedSource, fits
from source_payout import Payout, specification

# Audit.Accounts.owedBy. Neither lent counters nor unpaid PnL are deposits.
PORTFOLIO = {"capital": 104, "locked": 112}
MARKET = {"pool": 360, "cross": 368, "rewards": 400, "buffer": 392}
INTERNAL = {10, 11, 12, 13, 15, 17, 23}
PAYMENTS = {6, 7, 8, 9, 21, 24, 25}


def payment(project, source, tag, effects):
    label = "Never 5 payment " + str(tag)
    incoming = tag in TARGET
    if incoming:
        p = Credit(source)
        domain = z.And(*p.domain, p.ix[0, 1] == tag)
        allowed, claims = pay_in(p, tag, current=True)
        role, qty = "goal", p.payload[1]
        vault_field = p.dex[40, 32]
    elif tag == 7:
        # The generated eight-leg scan is read only. Ignore its refusals,
        # proving the implication on a superset of the successful calls.
        p, _ = parse(source, current=True, withdraw_all=True)
        domain, allowed, claims = z.And(*p.domain), p.allowed, p.effects
        role, qty = "portfolio", p.qty
        vault_field = p.before["dex", 40, 32]
    else:
        p = Payout(source)
        domain, allowed, claims, _, _ = specification(p, tag, full_buffer_if_uncleared=tag == 25)
        role, qty = "market", p.payload[1]
        vault_field = p.before["dex", 40, 32]

    # Recheck the actual direct destinations in the typed body as well as
    # the interpreter's successful-store frame. Exactly one external call.
    require(effects["direct_data_writes"] == [role] and len(effects["primitives"]) == 1,
            label + " singleton write set")
    key = p.meta[role]["key"]
    dex = p.meta["dex"]["key"]
    vault = p.meta["vault"]["key"]
    src, dst = ((p.meta["source"]["key"], vault) if incoming
                else (vault, p.meta["destination"]["key"]))
    portfolio = tag in (6, 7)
    link = (role, 8 if portfolio else 16, 32)
    marker = (role, 0, 4)
    magic = int.from_bytes(b"PFLO" if portfolio else b"MKTP", "little")
    success = z.And(domain, p.ok)
    prove(label + " transfer and record identity", success, z.And(
        allowed, *claims.values(), p.ix[0, 1] == tag, fits(qty, 8),
        vault_field == vault, src != dst, p.before[marker] == magic, p.after[marker] == magic,
        p.before[link] == dex, p.after[link] == dex))

    if tag in (8,24):
        prove("CrossMarginBufferStays credit "+str(tag),success,
              z.And(p.after[role,368,8]>=p.before[role,368,8],
                    *(p.after[role,i,8]==p.before[role,i,8] for i in (360,376,384))))
    if tag==9:
        signer = p.meta["authority"]["key"]
        prove("CrossMarginBufferStays only its key",success,
              z.And(p.signed,signer!=0,signer==p.before[role,112,32]))

    # Evaluate both sides of MarketOf/PortfolioOf for the watched DEX.
    # The two sizes are exclusive and ownership is supplied by the ABI.
    watched_dex, watch = z.Ints("watched_dex watched_vault")
    local = watched_dex == dex
    def record(state):
        belongs = z.And(state[marker] == magic, state[link] == watched_dex)
        fields = PORTFOLIO if portfolio else MARKET
        return {"balances." + field: (z.If(belongs, state[role, fields[field], 8], 0)
                                      if field in fields else z.IntVal(0))
                for field in (*PORTFOLIO, *MARKET)}

    before, after = record(p.before), record(p.after)
    debt0, debt1 = z.Sum(list(before.values())), z.Sum(list(after.values()))
    foreign = z.Not(local)
    # Only the selected record's contribution changes. This holds for all
    # DEXes, with zero contribution to every DEX other than the selected one.
    keys = z.And(fits(watched_dex, 32), fits(watch, 32), (watch == vault) == local)
    prove(label + " actual owedBy delta", z.And(success, keys), z.And(
        debt1 - debt0 == z.If(local, qty if incoming else -qty, 0),
        z.Implies(foreign, z.And(debt0 == 0, debt1 == 0))))

    # Successful SPL on ordinary funded accounts. The two endpoints are
    # distinct and destination may be a vault of another DEX. A deposit
    # cannot take from that vault, even through delegate authorization.
    old, source_balance, destination_balance = z.Ints("old_tokens source_units destination_units")
    funded = [success, keys, words(old, source_balance, destination_balance),
              source_balance >= qty, destination_balance <= MAX - qty,
              z.Implies(watch == src, source_balance == old),
              z.Implies(watch == dst, destination_balance == old)]
    if incoming:
        payer = p.meta["payer"]["key"]
        owner, delegate, option = z.Ints("source_owner source_delegate source_option")
        funded += [payer != watch, z.Implies(src == watch, z.And(owner == watch, option == 0)),
                   z.Or(owner == payer, z.And(option == 1, delegate == payer))]
        prove(label + " no transfer from another vault", z.And(*funded), src != watch)
    committed = z.And(*funded)
    new = z.If(src == watch, source_balance - qty,
               z.If(dst == watch, destination_balance + qty, old))
    # Singleton lists are Nodup independently of the other account metas.
    # A different record is untouched by the checked source destinations
    # and, by the SPL frame premise, untouched by the external call.
    other_key, prior = z.Ints("other_key other_owed")
    outside = z.If(other_key == key, debt1, prior)
    prove(label + " singleton mine and outside frame", committed, z.And(
        fits(new, 8), debt1 + old <= debt0 + new,
        z.Implies(other_key != key, outside <= prior)))
    prove(label + " same DEX", z.And(committed, local), debt1 + old == debt0 + new)
    prove(label + " other DEX", z.And(committed, foreign), new >= old)
    if not incoming:
        prove(label + " payout to a different DEX vault",
              z.And(committed, foreign, watch == dst, qty > 0), new == old + qty)
    if tag == 7:
        prove(label + " ALL with zero free capital",
              z.And(committed, local, p.ix[1, 8] == MAX, p.before[role, 104, 8] == 0),
              z.And(new == old, debt1 == debt0))

    return observations(project, "vault_record", 3, {
        **before, "balances.key": key, "balances.vault": old, "tag": p.ix[0, 1],
        "quantity": qty, "same_dex": z.If(local, 1, 0),
        "received_here": z.If(watch == dst, 1, 0)},
        {**after, "balances.vault": new}, None, committed, label)


def untouched(ranges, protected):
    return not any(start < offset + width and offset < end
                   for _, start, end in ranges for offset, width in protected)


def no_payment(source, tag, item, effects):
    # Choose mine = [] when no individual record gains, even for a close.
    # The identity tests in owedBy include the marker and the DEX key.
    markets = item["market_write_ranges"]
    portfolios = item["portfolio_write_ranges"]
    writes = effects["direct_data_writes"]
    if tag in INTERNAL:
        return "see redistribution proof and frame premises in the internal transfer reports"
    require(item["external_calls"] == 0, "unexpected external call " + str(tag))
    if tag == 0:
        fresh_vault(source)
        require(not markets and not portfolios, "DEX creation changed a paying record")
        return "fresh token account, no change to existing records"
    if tag == 2:
        p = CheckedSource(source)
        require(not portfolios and set(writes) == {"dex", "market"} and
                all(z.is_true(z.simplify(p.after["market", at, 8] == 0))
                    for at in MARKET.values()), "new market must owe zero")
        return "market starts with all four pots zero"
    if tag == 5:
        lines = [s.strip() for s in source.splitlines() if s.strip()]
        # The declared fixed prefix ends at byte 72, before both balances.
        require(not markets and writes == ["portfolio"] and
                "account portfolio signer mut owned prefix magic:u32 bankrupt:u32 exchange:pubkey trader:pubkey"
                in lines and "require data_len(portfolio) == 904 else 32" in lines and
                not any(s.startswith(("if ", "for ")) for s in lines) and
                lines[-4:] == ["zero_tail(portfolio)", "let now:u64 = clock_slot()",
                              "log64(5, now, 0, 0, 0)", "accept"], "new portfolio zero tail")
        return "zero_tail clears free and locked capital"
    if tag in (19, 26, 27):
        role = "market" if tag == 26 else "portfolio"
        require(item["closed"] == [role] and not writes, "unexpected write on close")
        return "removed record owes zero, rent changes only lamports"
    m_id, p_id = [(0, 4), (16, 32)], [(0, 4), (8, 32)]
    if tag == 16:
        p = Resolve(source)
        require(not portfolios and writes == ["market"] and untouched(markets, m_id),
                "resolution changed membership")
        def owed(state):
            return z.Sum([state["market", at, 8] for at in MARKET.values()])
        prove("Never 5 resolution preserves the four pots together",
              z.And(*p.domain, p.ok), owed(p.after) == owed(p.before))
        return "resolution preserves the market sum"
    require(tag in (4, 14, 22) and not item["closed"] and
            untouched(markets, m_id + [(i, 8) for i in MARKET.values()]) and
            untouched(portfolios, p_id + [(i, 8) for i in PORTFOLIO.values()]),
            "unclassified record change " + str(tag))
    return "record identities and all owedBy lanes untouched"


def verify(project, history):
    build = json.loads((project/"build.json").read_bytes())
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    verify_image(build, (project/"program.elf").read_bytes())
    require(build["compiler"] == CURRENT_COMPILER and build["reference"] == UPSTREAM and
            build["generated"] == TAGS and not build["manual"] and
            PAYMENTS == set(TARGET) | DEBITS, "unexpected Core project or payment set")
    # Changes to cash and loans on the group paths are checked again in
    # current_lending. Resolution and claim are checked in current_covered.
    writers = {int(key) for key,item in history["selectors"].items()
               if any((lo<376 and hi>368) or (lo<392 and hi>384)
                      for _,lo,hi in item["market_write_ranges"])}
    require(writers=={2,8,9,10,11,12,15,16,17,23,24},"cross buffer writers")
    contracts, selectors = [], {}
    for tag in TAGS:
        key = str(tag)
        row, item = rows[key], history["selectors"][key]
        path = project/row["output"]
        require(path.parent == project and row["generated"], "missing selector " + key)
        data = path.read_bytes()
        digest = sha256(data).hexdigest()
        require(digest == row["source_sha256"] == build["bindings"][key]["source"] ==
                item["source_sha256"], "unbound record frame " + key)
        source = data.decode("ascii")
        effects = footprint(tag, source)
        if tag in PAYMENTS:
            require(item["external_calls"] == 1 and not item["closed"], "expected one payment")
            contracts.append(payment(project, source, tag, effects))
            case = "singleton mine, actual record and token deltas"
        else:
            case = no_payment(source, tag, item, effects)
        selectors[key] = dict(source_sha256=digest, case=case)
    return dict(targets=["Never.RecordsFollowTheVault","Headline.CrossMarginBufferFallsOnlyByItsKey"], scope=__doc__, selectors=selectors,
                contracts=contracts, payment_selectors=sorted(PAYMENTS),
                record_conservation_premises=sorted(INTERNAL), history_proved=False,
                formal_equivalence=False)
