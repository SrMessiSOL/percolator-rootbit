"""Verify the bounded, typed Rootbit transitions for the three offer handlers."""
from hashlib import sha256
from pathlib import Path
import json
import os
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
COMPILER = Path(os.environ["ROOTBIT_HOME"]).resolve()
sys.path[:0] = [str(HERE), str(COMPILER)]
from current_core import pin, CURRENT_COMPILER, UPSTREAM, verify_image, register_options
from rb.bounded_paths import execute
from port_cli import require


def cover(project,tag,t,info):
    """Partition every instantiated guard of the typed execution.

    The wide division and other arithmetic rules below are about definedness.
    Economic preconditions are checked independently by the audit projections.
    """
    from collections import Counter
    row = json.loads((project/"current-offer_call.json").read_bytes())["selectors"][str(tag)]
    cert = row["composition"]
    require(row["source_sha256"]==info["binding"]["source"] and row["composed_source_guards"]
            and cert["guards"]==len(cert["ordered_guards"]),"unbound control certificate")
    by_site = {(e.line,e.loops):e for e in t.events if e.op=="require"}
    require(set(cert["ordered_guards"])=={str(k[0]) for k in by_site},"missing source predicates")
    covered = {i for start,stop in info["memory"]["condition_ranges"] for i in range(start,stop)}
    limits = info["memory"]["before_fill"]
    require(limits==dict(weight=16**7,touched0=16**7-1,touched1=16**7-1),"cursor invariant")
    arithmetic = set(info["arithmetic"]["lines"])
    invocation = {e.line for e in t.events if e.op=="invoke"}
    counts = Counter()
    for i,(kind,site,pred) in enumerate(zip(t.guard_kinds,t.guard_sites,t.conditions,strict=True)):
        line,loops = site
        if i<t.setup:
            require(kind=="setup" and not line,"unexpected prior condition")
        elif kind=="require":
            e = by_site.pop(site)
            bound = e.value if z.is_true(e.path) else z.Implies(e.path,e.value)
            require(z.eq(bound,pred),"detached predicate")
        elif kind in ("read","write"):
            require(i in covered,("unproved byte range",tag,line,loops))
        elif kind=="arithmetic":
            require(line in arithmetic or line in invocation,("unproved integer site",tag,line,loops))
        else:
            require(kind=="cpi" and tag==23 and line in invocation,"unmodeled guard "+kind)
        counts[kind] += 1
    require(not by_site and counts["setup"]==t.setup and counts["cpi"]==(6 if tag==23 else 0),
            "guard coverage")
    print("Guard partition",tag,dict(counts),flush=True)
    return dict(instances=dict(counts),explicit_sites=cert["guards"],
                control_sha256=cert["certificate_sha256"])


def handler(tag,project,meta,inventory):
    row = inventory["selectors"][str(tag)]
    binding = meta["bindings"][str(tag)]
    source = (project/row["output"]).read_text()
    require(sha256(source.encode()).hexdigest()==binding["source"]==row["source_sha256"],
            "unexpected handler")
    flags = dict(register_options())
    flags.update(compact_predicates=True,signed_word=True)
    frontend = {k:flags[k] for k in ("compact_predicates","signed_word","byte_stores",
                "skip_quotient_zeros","word_quotients","fused_borrow") if k in flags}
    policy = tuple(meta["owner_reply"]["23"]) if tag==23 else None
    t = execute(source,owner_reply=policy,frontend=frontend)
    require(t.ir_sha256==binding["ir"],"different IR")
    require(t.group_size==16 and len(t.calls)==int(tag==23),"unexpected group or CPI")
    require(len(t.guard_sites)==len(t.conditions),"unbound safety test")
    fixed = set(t.p.accounts)
    changed = {e.name for e in t.events if e.op=="set" and "." in e.name}
    tails = {e.name for e in t.events if e.op=="store64"}
    require(tails==({"loser","taker"} if tag==15 else {"bid","ask"}),"unexpected portfolio roles")
    for k,entry in t.initial.items():
        role,_,field = k.partition(".")
        if role=="context" and field!="key" and tag==23:
            continue
        if k in changed:
            require(field not in ("key","size","owner","lamports","holder","exchange","matcher"),
                    "frame violation "+k)
        else:
            require(z.eq(entry,t.env[k]),"unexpected scalar effect "+k)
    for role in fixed-tails-({"context"} if tag==23 else set()):
        require(z.eq(t.memory[role],t.entry_memory[role]),"unexpected byte effect")
    if tag==23:
        # Only the owner at invocation matters. The protected token
        # account of any DEX cannot be the writable matcher context.
        from rb.language import SPL, SPL22, address
        from backing_invariants import prove
        classic,modern = (int.from_bytes(address(p),"little") for p in (SPL,SPL22))
        owner = t.initial["context.owner"]
        program = t.initial["matcher_program.key"]
        checks = [c for c,k in zip(t.conditions,t.guard_kinds,strict=True) if k=="cpi"]
        require(z.eq(checks[1],owner==program) and z.eq(checks[2],z.And(
                program!=t.program_id,program!=classic,program!=modern)),"missing owner dispatch checks")
        prove("StaysSane protected SPL cannot be writable context",z.And(checks[1:3]),owner!=classic)
        call, = t.calls
        require((call["program"],call["writer"])==policy and len(call["words"])==48 and
                len(call["fixed"])==2 and not z.eq(t.entry_memory["context"],t.memory["context"]),
                "reply does not use returned bytes")
    info = dict(selector=tag,binding=binding,events=len(t.events),conditions=len(t.conditions),
                writes=sum(e.op=="store64" for e in t.events),changed=sorted(changed),
                owner_reply=policy,formal_equivalence=False)
    print("Native bounded",tag,info["events"],info["writes"],"writes",flush=True)
    from current_offer_state import check_trace
    from current_bounded_cases import unroll
    errors = []
    try:
        info["state"] = check_trace(tag,t)
    except Exception as e:
        errors.append(e)
    import current_offer_index, current_arithmetic, current_offer_bounds, current_offer_units
    import current_offer_traversal, current_trade_admission, current_takeover_admission
    import current_sane_offer, current_offer_setup, take_join, trade_join
    import current_reservations
    if tag==15:
        import take_full, take_gain, current_takeover_total
        joins = (("entry_join",take_join),("economics",take_full),("hit",take_gain),
                 ("takeover_total",current_takeover_total))
    else:
        joins = (("entry_join",trade_join),)
    admission = current_takeover_admission if tag==15 else current_trade_admission
    for label,module in (("index",current_offer_index),("units",current_offer_units),
                         ("memory",current_offer_bounds),("arithmetic",current_arithmetic),
                         ("traversal",current_offer_traversal),("economic",admission),
                         ("sane_offer",current_sane_offer),("loader",current_offer_setup),
                         ("reservations",current_reservations),*joins):
        try:
            info[label] = module.verify(tag,t,source)
        except Exception as e:
            errors.append(e)
    if tag!=15:
        try:
            import current_trade_scan
            info["first"] = current_trade_scan.verify(tag,t,source,project)
        except Exception as e:
            errors.append(e)
    if "traversal" in info and "economic" in info and (tag==15 or "first" in info):
        try:
            structural = set(info["traversal"]["guard_sites"])
            report = info["economic"]
            economic = (set(report["fixed_sites"]+report["economic"]["sites"])
                        if tag==15 else set(report["sites"]+info["first"]["sites"]))
            sites = {e.line for e in t.events if e.op=="require"}
            require(structural|economic==sites,("incomplete admission binding",tag,
                    sorted(sites-(structural|economic)),sorted((structural|economic)-sites)))
            require(info["traversal"]["instances"]==sum(e.op=="require" and e.line in structural
                    for e in t.events),"incomplete traversal expansion")
            # The same line is visited many times. Require an exact
            # partition at both the textual and the expanded levels.
            require(not structural & economic,"overlapping admission sites")
            if tag==15:
                visits = len(report["fixed_sites"])+sum(report["economic"]["instances"].values())
            else:
                require(not set(report["sites"]) & set(info["first"]["sites"]),"scan/fill overlap")
                visits = report["instances"]+info["first"]["instances"]
            expanded = info["traversal"]["instances"]+visits
            require(expanded==sum(e.op=="require" for e in t.events),
                    ("incomplete admission expansion",tag,expanded))
            info["explicit_instances"] = expanded
            info["explicit_sites"] = len(sites)
            print("Admission operands",tag,len(sites),"require sites",expanded,"instances",flush=True)
        except Exception as e:
            errors.append(e)
    if "arithmetic" in info and "memory" in info:
        try:
            info["partition"] = cover(project,tag,t,info)
        except Exception as e:
            errors.append(e)
    info["examples"] = []
    for reduce in ((False,True) if tag==11 else (False,)):
        try:
            info["examples"].append(unroll(tag,t,reduce))
        except Exception as e:
            errors.append(e)
    if errors:
        raise ExceptionGroup("selector "+str(tag),errors)
    return info


def main(project):
    pin(COMPILER,CURRENT_COMPILER)
    meta = json.loads((project/"build.json").read_text())
    inventory = json.loads((project/"inventory.json").read_text())
    verify_image(meta,(project/"program.elf").read_bytes())
    require(meta["reference"]==UPSTREAM and meta["compiler"]==CURRENT_COMPILER,"incorrect pin")
    reports,errors = [],[]
    for tag in (11,15,23):
        try:
            reports.append(handler(tag,project,meta,inventory))
        except Exception as e:
            errors.append(e)
    if errors:
        raise ExceptionGroup("bounded proofs",errors)
    (project/"bounded.json").write_text(json.dumps(reports,indent=2)+"\n")


if __name__=="__main__":
    main(Path(sys.argv[1]))
