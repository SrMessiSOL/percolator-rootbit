"""Bind generated exports to a caller-supplied Rootbit bundle policy.

The source of an unsupported route is retained only in explicit partial mode.
A source shared by several routes may split into separate bodies. Policies
follow each body, and conflicting permissions or errors are rejected.
"""
from collections import Counter,defaultdict
from hashlib import sha256
from port_cli import require
from port_project import digest


def register_options():
    """Apply the same opt-in compiler flags to every route of a bundle."""
    from rb.build_profile import CALLS
    return dict(**CALLS, compact_ratios=True, path_bounds=True, bounded_ratios=True,
                word_quotients=True, scalar_cleanup=True, compact_words=True, frame_registers=True)


def link_plan(inventory,sources,routes,options,*,partial=False):
    rows={int(tag):row for tag,row in inventory["selectors"].items()}
    counts=Counter(t for t,_ in routes)
    require(len(rows)==len(inventory["selectors"]) and rows.keys()==counts.keys(),"incompatible dispatch table")
    done={t for t,r in rows.items() if r["generated"]}
    missing=sorted(rows.keys()-done)
    require(missing==inventory["missing"] and inventory["complete"]==(not missing),"inconsistent project status")
    require(not missing or partial, "untranslated selectors: "+str(missing))
    require(done and {rows[t]["output"] for t in done}==sources.keys(),"unexpected project outputs")
    bound=[]
    split=defaultdict(set)
    for tag,old in routes:
        replacement=old
        if tag in done:
            row=rows[tag]
            require(counts[tag]==1, "ambiguous multiple entry variants for selector "+str(tag))
            replacement=sources[row["output"]]
            require(digest(replacement)==row["source_sha256"],"modified generated handler")
        split[old].add(replacement)
        bound.append((tag,replacement))
    require(len({src for _,src in bound})==sum(map(len,split.values())),"distinct sources collapsed")
    flags=dict(options)
    for name,policy in options.items():
        if isinstance(policy,dict):
            if not (policy.keys() & split.keys()):
                continue
            require(policy.keys()<=split.keys(),"mixed source and non-source policy "+name)
            flags[name]={new:data for old,data in policy.items() for new in split[old]}
        elif isinstance(policy,(set,frozenset)) and policy & split.keys():
            require(policy<=split.keys(),"unknown source in "+name)
            flags[name]=type(policy)(new for old in policy for new in split[old])
    return bound,flags


def build(inventory,sources,routes,options,*,partial=False):
    from rb import ir
    from rb.checks.check_bundle import check_bundle
    from rb.dispatch import bundle
    bound,flags=link_plan(inventory,sources,routes,options,partial=partial)
    image=bundle(bound,**flags)
    checked=check_bundle(bound,image,reads=True,fixed_regions=True,direct_fields=True,**flags)
    fingerprint=sha256(image).hexdigest()
    require(checked["elf_sha256"]==fingerprint,"linked image digest mismatch")
    handlers=checked["handlers"]
    require(Counter(t for t,_ in bound)==Counter(t for row in handlers for t in row["selectors"]),
            "linked selector variants changed")
    frontend={k:flags[k] for k in ("compact_predicates","signed_word","byte_stores","skip_quotient_zeros",
                                  "word_quotients","fused_borrow") if k in flags}
    lowered={}
    for k,row in inventory["selectors"].items():
        if not row["generated"]:
            continue
        tag=int(k)
        handler,=[h for h in handlers if tag in h["selectors"]]
        ir_sha=sha256(ir.encode_typed(sources[row["output"]],**frontend)[0]).hexdigest()
        require(ir_sha==handler["ir_sha256"],"linked IR mismatch for selector "+str(k))
        lowered[tag]=dict(source=row["source_sha256"],ir=ir_sha,offset=handler["start"])
    return image,dict(elf_sha256=fingerprint,size=len(image),generated=sorted(lowered),bindings=lowered,
                      manual=inventory["missing"],complete=inventory["complete"],formal_equivalence=False)
