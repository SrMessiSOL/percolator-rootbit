"""Model lemmas for packed Walk order and in-place temporary storage.

Assume successful checked matching, separate fixed accounts, sequential
execution and no concurrent mutation. The input to the packing proof is
the sequence of matched places. The storage proof treats settlement's
loss, lock, credit and post-payment decision as arbitrary valid inputs.
Lift to a program proof still requires the whole Walk callbacks, account
validation, compiled memory accesses, transaction rollback and runtime.
The source checks below bind selected operations, not the control-flow graph.
"""
from pathlib import Path
import re
import sys

import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from backing_invariants import MAX, mutation, prove, require, words


def check_shape(text, temporary):
    lines = [s.strip() for s in text.splitlines() if s.strip() and not s.strip().startswith("#")]
    def one(pattern):
        hits = [m for line in lines if (m := re.fullmatch(pattern, line))]
        require(len(hits)==1, "missing or repeated operation: "+pattern)
        return hits[0]

    count = int(one(r"for h in 0\.\.(\d+)")[1])
    first, stride = map(int, one(r"if load8\(portfolio, (\d+) \+ h \* (\d+)\) != 0").groups())
    extent = int(one(r"require data_len\(portfolio\) == (\d+) else \d+")[1])
    require((count,first,stride,extent)==(8,136,96,904),"unexpected input ABI")
    require(first+count*stride==extent, "array bound")
    second = "slot" if temporary else "at"
    selected = [line for line in lines if re.search(r"\b(order|factor)\b",line)]
    require(selected==["var order:u64 = 0", "var factor:u64 = 1",
                       "order = order + place * factor", f"factor = factor * {count}",
                       f"let {second}:u64 = (order % {count}) * {stride}", f"order = order / {count}"],
            "changed packed arithmetic")
    required = ["require len(books) == active else 122", "for j in 0..len(books)",
                "require market.mid > previous else 110","previous = market.mid",
                f"if load8(portfolio, {first} + i * {stride}) != 0",
                f"if load64(portfolio, {first+8} + i * {stride}) == market.mid",
                "place = i",f"require place < {count} else 125",selected[2],selected[3],
                f"let offset:u64 = place * {stride}", f"let base:u64 = {first} + offset",
                "require key_matches(portfolio, base + 16, market) == 1 else 110",
                "let side:u64 = load8(portfolio, base + 1)", "let entry:u64 = load64(portfolio, base + 56)",
                "var index:u64 = market.short_k","if side == 1","index = market.long_k",
                "if side == 0","index = entry","var loss:u64 = 0","if index >= entry"]
    stores = ["store64(tail(portfolio), offset + z * 8, 0)",
              *(f"store64(tail(portfolio), offset + {offset}, {v})"
                for offset,v in zip((56,64,72,80,88),("index","unpaid","mm","im","lock")))]
    require(not any(re.match(r"market\.(long_k|short_k|mid) =",s) for s in lines), "market identity changed")
    if temporary:
        required.extend(["if side != 0","index = loss"])
    required.extend([f"for z in 0..{stride//8}",*stores,
                     "for k in 0..len(books)" if temporary else f"for n in 0..active limit {count}",
                     selected[4],selected[5]])
    if temporary:
        required.extend([f"let direction:u64 = load8(portfolio, {first+1} + slot)","if direction != 0",
                         f"let due:u64 = load64(portfolio, {first+56} + slot)", "if due == received",
                         "var current:u64 = market.short_k","if direction == 1","current = market.long_k",
                         "store64(tail(portfolio), slot + 56, current)", f"for e in 0..{stride//8}",
                         "store64(tail(portfolio), slot + e * 8, 0)"])
        stores.extend([required[-3],required[-1]])
    else:
        required.extend([f"let fee:u64 = load64(portfolio, {first+72} + at)",
                         f"let held:u64 = load64(portfolio, {first+88} + at)",
                         "store64(tail(portfolio), at + 88, total)"])
        stores.append(required[-1])
    require([s for s in lines if "store" in s and "portfolio" in s]==stores,"unexpected table write")
    cursor = 0
    for line in required:
        require(line in lines[cursor:], "out of sequence: "+line)
        cursor = lines.index(line,cursor)+1
    return count, first, stride, extent


def matched(n):
    # A successful visit either erases this place or preserves its id.
    # Erasure excludes a later active match. Preservation would force
    # two passed IDs to agree, contradicting their strict ordering.
    p, q, older, newer = z.Ints("p q older newer")
    cleared = z.Bool("cleared")
    domain = z.And(0<=p,p<n,0<=q,q<n,words(older,newer),older<newer,
                   z.Implies(p==q,z.And(z.Not(cleared),older==newer)))
    prove("ordered matches select distinct places",domain,p!=q)
    # Each visit contributes one to the count of exactly one place.
    # The pair lemma bounds this multiplicity by one for the entire walk.
    visits = z.IntVector("visits",n)
    active = z.IntVector("active",n)
    coverage = z.And(z.Sum(visits)==z.Sum(active),
                     *(z.And(0<=v,v<=a,a<=1) for v,a in zip(visits,active)))
    prove("count and distinct active places give exact coverage",coverage,
          z.And(*(v==a for v,a in zip(visits,active))))


def packing(n):
    # All lengths, including zero. Digits above the last match are padding.
    count = z.Int("count")
    places = z.IntVector("place",n)
    domain = z.And(0<=count,count<=n,*(z.And(0<=p,p<n) for p in places))
    digits = [z.If(i<count,p,0) for i,p in enumerate(places)]
    prefix = z.IntVal(0)
    bounds = []
    for i,digit in enumerate(digits):
        factor = n**i
        prefix = prefix + digit * factor
        bounds.extend([digit*factor<=MAX, prefix>=0, prefix<n*factor, n*factor<=MAX])
    # The relation between the packed word and every successive suffix
    # is linear. Quotient/remainder correctness then follows by induction.
    suffix = [z.Sum([digits[k]*n**(k-i) for k in range(i,n)]) for i in range(n)]+[z.IntVal(0)]
    prove("packed prefix bounds and one carry-free digit per visit",domain,
          z.And(*bounds,prefix==suffix[0],
                *(suffix[i]==digits[i]+n*suffix[i+1] for i in range(n)),
                *(z.Implies(count==i,suffix[i]==0) for i in range(n+1))))
    d,tail = z.Ints("digit suffix")
    word = d+n*tail
    valid = z.And(0<=d,d<n,0<=tail,word<=MAX)
    prove("decode current place then retain the exact suffix",valid,z.And(word%n==d,word/n==tail))
    mutation("wrong order divisor",valid,word/(n-1)==tail,word/n==tail)


def frame(n,first,stride,end):
    i,j,byte = z.Ints("place_i place_j byte")
    before,stored = z.Ints("before stored")
    target = first+stride*i
    other = first+stride*j+byte
    valid = z.And(0<=i,i<n,0<=j,j<n,i!=j,0<=byte,byte<stride,
                  0<=before,before<256,0<=stored,stored<256)
    def update(size):
        return z.If(z.And(target<=other,other<target+size),stored,before)
    prove("a bounded clear or partial write preserves every other place",valid,
          z.And(first<=target,target+stride<=end,first<=other,other<end,update(stride)==before))
    mutation("one byte past a complete clear",valid,update(stride+1)==before,update(stride)==before)
    side,index,loss,entry,own,other_k = z.Ints("side index loss entry long_k short_k")
    paid = z.Int("paid")
    active = side!=0
    selected = z.If(side==1,own,other_k)
    expected = z.If(active,selected,entry)
    # A flat position has no index change. The fixed-point loss term
    # therefore vanishes. A full pre-payment erasure only touches flat rows.
    live = z.And(words(index,loss,entry,own,other_k,paid),0<=side,side<=255,index==expected,
                 z.Implies(index>=entry,loss==0),paid<=loss)
    staged = z.If(active,loss,index)
    restored = z.If(active,z.If(staged==paid,selected,0),staged)
    final = z.If(loss==paid,index,0)
    prove("non-flat holds exact debt and payment restores the index or clears it",live,
          z.And(z.Implies(active,staged==loss),z.Implies(z.Not(active),loss==0),restored==final))
    mutation("debt left in a restored index",live,staged==final,z.And(active,paid==loss,restored==final))
    mutation("opposite index on a fully paid position",live,
             z.If(side==1,other_k,own)==final,z.And(active,paid==loss,restored==final))


if __name__ == "__main__":
    layouts = []
    for name, temporary in (("refresh",False),("liquidate",True)):
        text = (HERE/(name+".root")).read_text()
        layouts.append(check_shape(text,temporary))
        try:
            check_shape(text.replace("order = order / 8","order = order / 7"),temporary)
        except AssertionError:
            print("SOURCE MUTATION REJECTED",name)
        else:
            raise AssertionError("changed order decoder accepted")
    require(layouts[0]==layouts[1],"different Walk state shapes")
    matched(layouts[0][0])
    packing(layouts[0][0])
    frame(*layouts[0])
