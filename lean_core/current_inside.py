"""Core's listed dispatch and check-time field bounds.

Inspect every named data and input field in the typed handlers after
the address and minimum-size checks. Header lengths exclude metadata.
Use the pinned loader semantics and the previously checked dispatch
comparison sites. This is a field projection of ChecksInside. Dynamic
walks over remaining accounts, matcher returns, calls and executable
reads are outside this check.
"""
from hashlib import sha256
import json

import z3 as z
from rb import ir
from rb.language import Program, SIZES

from backing_invariants import require, words
from current_core import TAGS
from current_trading import observe
from rootbit_observations import observations


def listed(project):
    dispatch = json.loads((project/"dispatch.json").read_bytes())
    build = json.loads((project/"build.json").read_bytes())
    table = dispatch["selectors"]
    require(table==TAGS and build["elf_sha256"]==dispatch["elf_sha256"]
            ==sha256((project/"program.elf").read_bytes()).hexdigest(),"dispatch image")
    length,opcode = z.Ints("length opcode")
    domain = z.And(words(length),0<=opcode,opcode<256)
    selected = z.And(length>0,z.Or(*(opcode==k for k in table)))
    return observations(project,"listed_selector",3,{"balances.key":z.IntVal(0),
        "balances.selected":z.IntVal(0),"size":length,"opcode":opcode},
        {"balances.selected":opcode},None,z.And(domain,selected),
        "OnlyListed byte membership",admission=(domain,selected))


def bounds(project,tag,program):
    spans = []
    def add(name,fields,base,size):
        for label,(offset,kind) in fields.items():
            width = int(kind[6:]) if kind.startswith("opaque") else SIZES[kind]
            start = offset-base
            require(0<=start<start+width<=size,(tag,name,label,start,width,size))
            spans.append((name+"."+label,start,width,size))
    add("ix",program.inputs,0,program.input_size)
    for role in [*program.accounts.values(),*program.group.values()]:
        if role.fields:
            add(role.name,role.fields,88,role.minimum if role.size is None else role.size)
    require(spans,"empty layout "+str(tag))
    # One solver case ranges over all fields on this operation. Permit
    # any extra bytes, with no upper bound beyond the machine word.
    off,w,n = z.Ints("offset width available")
    valid = z.And(words(n),z.Or(*(z.And(off==start,w==width,n>=size)
                  for start,width,size in sorted({s[1:] for s in spans}))))
    proof = observe(project,"check_inside",2,dict(offset=off,width=w,available=n),{},
                    dict(past=off+w),valid,"CoreChecksInside fields "+str(tag))
    return spans,proof


def verify(project,history):
    rows = json.loads((project/"inventory.json").read_bytes())["selectors"]
    spans,bindings,contracts = {},{},[listed(project)]
    for tag in TAGS:
        key = str(tag)
        raw = (project/rows[key]["output"]).read_bytes()
        digest = sha256(raw).hexdigest()
        require(rows[key]["generated"] and digest==rows[key]["source_sha256"]
                ==history["selectors"][key]["source_sha256"],"layout digest "+key)
        bindings[key] = digest
        p = Program(ir.encode_typed(raw.decode("ascii"))[0])
        spans[key],spec = bounds(project,tag,p)
        contracts.append(spec)
    return dict(targets=["Program.OnlyListed","Percolator.CoreChecksInside"],
                contracts=contracts,source_sha256=bindings,scope=__doc__,
                fields=spans,formal_equivalence=False)
