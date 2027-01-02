"""Sane position identity through the 8-row lookup, fill and finish.

Use distinct market IDs on entry, stable market keys, the checked
first-hit search, non-aliasing positional stores and the ABI for key
words. Zero is the sentinel for an unused row. Model both outcomes
of finish, including a retained flat row with a gain.
"""
from hashlib import sha256
import json

import z3 as z

from backing_invariants import prove, require, words
from current_trading import observe
from source_offer import PINS, shape, scan


def lookup():
    # Model the two accumulators from the pinned generated scan.
    used,ids,keys = (z.IntVector(name,8) for name in ("active","number","reference"))
    market,key = z.Ints("market_id market_key")
    hit,spare = z.IntVal(8),z.IntVal(8)
    sane,guards = [],[]
    for j,(active,n,k) in enumerate(zip(used,ids,keys,strict=True)):
        sane.extend([0<=active,active<256,(active==0)==(n==0),
                     0<=k,k<2**256,z.Implies(active==0,k==0)])
        sane.extend(z.Or(active==0,n!=ids[i]) for i in range(j))
        found = z.And(active!=0,n==market,hit==8)
        guards.append(z.Implies(found,k==key))
        hit = z.If(found,j,hit)
        spare = z.If(z.And(active==0,spare==8),j,spare)
    place = z.If(hit==8,spare,hit)
    admitted = z.And(words(market,*ids),market>0,0<=key,key<2**256,
                     *sane,*guards,place<8)
    def read(xs,i):
        return z.Sum([z.If(i==j,x,0) for j,x in enumerate(xs)])
    other,erased = z.Ints("other_index erased")
    domain = z.And(admitted,0<=other,other<8,other!=place,0<=erased,erased<=1)
    number,active,k,sibling = read(ids,place),read(used,place),read(keys,place),read(ids,other)
    prove("Sane no duplicate after first hit or free placement",domain,z.And(
          z.Or(z.And(active==0,number==0,k==0),z.And(active!=0,number==market,k==key)),
          sibling!=market,place>=0,place*96+96<=768,
          z.Or(96*other+96<=96*place,96*place+96<=96*other)))
    # The key stores use the four words of precisely this account.
    limbs = z.IntVector("key_limb",4)
    packed = sum(x*2**(64*i) for i,x in enumerate(limbs))
    prove("Sane pubkey in range",words(*limbs),z.And(0<=packed,packed<2**256))
    # Exhibit the Euclidean quotient and remainder instead of asking
    # the solver to eliminate nested divisions by powers of 2.
    for i,x in enumerate(limbs):
        low = sum(y*2**(64*j) for j,y in enumerate(list(limbs)[:i]))
        high = sum(y*2**(64*j) for j,y in enumerate(list(limbs)[i+1:]))
        q = high*2**64+x
        prove("Sane pubkey reassembly "+str(i),words(*limbs),
              z.And(packed==q*2**(64*i)+low,0<=low,low<2**(64*i),
                    high>=0,q-high*2**64==x,0<=x,x<2**64))
    return (dict(market_id=market,other_id=sibling,erased=erased),
            dict(number=number,used=active),
            dict(number=z.If(erased==1,0,market),used=1-erased),domain)


def verify(project,history):
    inventory = json.loads((project/"inventory.json").read_bytes())["selectors"]
    args,before,after,bounds = lookup()
    contracts,bindings = [],{}
    for tag in (11,15,23):
        k = str(tag)
        row = inventory[k]
        body = (project/row["output"]).read_bytes()
        digest = sha256(body).hexdigest()
        require(row["generated"] and digest==row["source_sha256"]==PINS[tag][1]
                ==history["selectors"][k]["source_sha256"],"Sane scan source "+k)
        bindings[k] = digest
        source = body.decode("ascii")
        shape(tag,source)
        lines = [s.strip() for s in source.splitlines()]
        roles = ("taker","loser") if tag==15 else ("bid","ask")
        search = scan(roles,True)
        start = lines.index(search[0])
        require(lines[start:start+len(search)]==search,"Sane scan and stores "+k)
        for i,role in enumerate(roles):
            # count_trade.row verifies the active byte packed at +0.
            # Check that only the twelve-word wipe can touch its identity
            # again. The remaining stores start at raw basis or later.
            stores = [x for x in lines if x.startswith(f"store64(tail({role}), ")]
            require(stores[:5]==[x for x in search if x.startswith(f"store64(tail({role}), ")]
                    and stores[-1]==f"store64(tail({role}), finish{i}pos + finish{i}clear * 8, 0)"
                    and len(stores)==(13 if tag==15 else 14),"Sane row frame "+role)
        contracts.append(observe(project,"sane_slot",2,args,before,after,bounds,
                                 "Sane unique slot and market "+k))
    return dict(scope=__doc__,contracts=contracts,source_sha256=bindings,
                targets=["Headline.KeepsSane","Headline.StaysSane"],formal_equivalence=False)
