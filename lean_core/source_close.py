"""Prove admission, destination and balance effects of the generated closes.

The model takes the correct tag, exact ABI, successful clock, distinct accounts,
permissions and owners as premises. The Rootbit close primitive has its specified
terminal effect. Its compiled zero range, beneficiary and credit offset must
also be checked against the exact linked image. Error ordering and Solana's
runtime remain outside this source claim.
"""
import re
import sys
from pathlib import Path

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from source_market import CheckedSource, ID, MAX, fits, prove, require


class Close(CheckedSource):
    def __init__(self, source, *, bounty=False):
        self.bytes = {}
        lines = [s for line in source.splitlines() if (s := line.split("#",1)[0].strip())]
        # Keep the exact terminal operation and admit only fixed one-byte
        # empty-record probes. The loop is unrolled with the declared stride.
        body = []
        i = 0
        while i < len(lines)-3:
            line = lines[i]
            loop = re.fullmatch(fr"for ({ID}) in 0\.\.(\d+)", line)
            if loop:
                m = re.fullmatch(fr"require load8\(({ID}), (\d+) \+ {loop[1]} \* (\d+)\) == (\d+) else (\d+)", lines[i+1])
                require(m and lines[i+2]=="done" and 1 <= int(loop[2]) <= 256, "unknown close loop")
                for j in range(int(loop[2])):
                    at = int(m[2]) + j*int(m[3])
                    body.append(f"require load8({m[1]}, {at}) == {m[4]} else {m[5]}")
                i += 3
                continue
            require(line.startswith(("program ","checked integers","input ","account ","require ","let ")),
                    "unsupported state change")
            body.append(line)
            i += 1
        policy = r"public_bounty" if bounty else r"public_refund"
        close = re.fullmatch(fr"close\(({ID}), ({ID}), ({policy}\()?({ID}\.{ID})(\))?\)",lines[-3])
        require(close and bool(close[3])==bool(close[5]),"expected terminal close")
        self.debit, self.credit, self.public, self.authority = close[1], close[2], bool(close[3]), close[4]
        super().__init__("\n".join(body+lines[-2:]))
        require(self.debit != self.credit and self.refs[self.authority][0]==self.debit,
                "close authority must be in the source record")
        source_balance = self.meta[self.debit]["lamports"]
        destination = self.meta[self.credit]
        self.credit_after = source_balance + destination["lamports"]
        if bounty:
            require(self.public and self.refs[self.authority] == (self.debit,4,1), "bounty must name the low flag byte")
            permitted = self.after[self.refs[self.authority]] == 1
        else:
            permitted = self.after[self.refs[self.authority]] == destination["key"]
        self.ok = z.And(self.ok, permitted, fits(self.credit_after, 8))

    def read(self, node):
        import ast
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id=="load8" and not node.keywords and len(node.args)==2):
            role, offset = node.args
            require(isinstance(role,ast.Name) and isinstance(offset,ast.Constant), "nonliteral byte address")
            pos = offset.value
            require(any(r==role.id and at<=pos<at+w for r,at,w in self.regions.values()), "byte outside record")
            k = role.id, pos
            if k not in self.bytes:
                self.bytes[k] = self.symbol(f"{role.id}_byte_{pos}",1)
            return self.bytes[k]
        return super().read(node)


def obligations(source, opcode):
    p = Close(source)
    public = opcode==26
    src, dst, size, key_at = (("market","destination",472,176) if public else
                              ("portfolio","beneficiary",904,40))
    require(p.roles==[(src,("mut","owned"),size),(dst,("mut",) if public else ("signer","mut"),0)]
            and p.size==1 and not p.written, "unexpected ABI or writes")
    require((p.public,p.debit,p.credit,p.refs[p.authority])==(public,src,dst,(src,key_at,32)), "authority")
    a,b = p.meta[src]["lamports"],p.meta[dst]["lamports"]
    fields = p.before
    admitted = [a>0,fields[src,0,4]==int.from_bytes(b"MKTP" if public else b"PFLO","little"),
                fields[src,key_at,32]==p.meta[dst]["key"], a+b<=MAX]
    if public:
        admitted.append(fields[src,4,1]==2)
        empty = [352,376,360,368,392,400]
    else:
        empty = [104,112,120,128]
        # Quantifying the eight slots is exact for this fixed portfolio ABI.
        for i in range(8):
            at = 136 + 96*i
            value = p.bytes.get((src,at))
            if value is None:
                value = p.symbol("missing_"+str(at),1)
            admitted.append(value==0)
    admitted += [fields[src,offset,8]==0 for offset in empty]
    allowed = z.And(*admitted)
    domain = z.And(*p.domain,p.ix[0,1]==opcode)
    event = z.And(*(x==y for x,y in zip(p.event,(opcode,p.clock,0,0,0),strict=True)))
    effect = z.And(p.credit_after==a+b, fits(p.credit_after,8), event)
    return domain, allowed, p.ok, effect


def verify(opcode, source, old, new):
    domain, allowed, ok, effect = obligations(source,opcode)
    prove(f"close {opcode} OnlyIf",domain,z.Implies(ok,allowed))
    prove(f"close {opcode} Works and refund",z.And(domain,allowed),z.And(ok,effect))
    require(source.count(old)==1, "missing mutation point")
    domain, allowed, ok, _ = obligations(source.replace(old,new),opcode)
    s = z.SolverFor("QF_LIA")
    s.add(domain,ok,z.Not(allowed))
    require(s.check()==z.sat, "undetected missing check")
    print("MUTATION REJECTED",opcode,old)


if __name__=="__main__":
    verify(19,(HERE/"close_portfolio.root").read_text(),"0..8","0..7")
    verify(26,(HERE/"close_market.root").read_text(),"require market.buffer == 0 else 119","")
