"""TradeText.PositionsMove and OthersKeepTheirs on both sides of one fill.

Apply to the units and new denominator of current_offer_units. A single
untouched leg and the aggregate of all untouched positions of a side use
the same lemma. The latter needs the Sane bound on their distinct union
with the two parties, not a sum of separately rounded amounts.

Use entry Sane, distinct revisited markets, the decoded unit rows, exact
floor or ceiling cuts at the generated conversions and the unchanged-row
frame. Factor the integer argument through universal polynomial identities
and linear implications. No hypothesis on the post-fill quotient other
than its defining division is used.
"""
from hashlib import sha256
import z3 as z
from backing_invariants import least, prove, require, words
from current_market_limits import OI, RAW
from current_trading import observe
from source_offer import PINS, shape


TARGETS = ["TradeOp11.WhatItDoes","TradeOp23.WhatItDoes",
           "TakeoverText.TakesWhatIsNeeded","TakeoverText.OnlyThisPositionMoves",
           "TakeoverText.OthersKeepTheirs"]


def sign():
    # One side retires, the other issues the balance. A full close
    # consumes the whole old leg even if its contracts rounded to zero.
    q,x,y,r,a,s,h,l,j = z.Ints("qty opposite same retired added opposite_raw same_raw left right")
    base = z.And(words(q,x,y,r,a,s,h,l,j),q>0,x<=s,y<=h,z.Or(s==0,h==0),
                 r==least(q,x),a==q-r,
                 z.Implies(r==x,l==0),z.Implies(z.And(a==0,h==0),j==0),
                 l+r>=x-1,l+r<=x+1,j>=y+a-1,j<=y+a+1)
    expected = y-x+q
    for direction in (-1,1):
        dist = (j-l-expected)*direction
        prove("PositionsMove signed "+str(direction),base,z.And(
            -1<=dist,dist<=1,z.Implies(q<=x,j==0),
            z.Implies(z.And(j==y+a,l+r==x),dist==0)))
    c,u,t,r,h,k = z.Reals("oi raw taken removed held_units contracts")
    prove("Takeover partial close leaves real units",
          z.And(0<c,c<=u,(t-1)*c<r*u,(r+1)*u<=k*u,k*u<=h*c),
          t<h,"QF_NRA")


def movement():
    # c, u are old contracts and units of the whole side. t units
    # retire r contracts, d units issue a contracts. In a full
    # retirement t includes all fractions of the old position.
    c,u,r,a,t,d,h,k = z.Reals("c u r a t d h k")
    E,F = t*c-r*u,a*u-d*c
    C,U = c-r+a,u-t+d
    base = z.And(c>=0,c<=u,u>0)
    full = z.And(r*u<=t*c,t*c<(r+1)*u)
    partial = z.And((t-1)*c<r*u,r*u<=t*c)
    issue = z.Or(z.And(a==0,d==0),z.And(d*c<=a*u,a*u<(d+1)*c))
    prove("Offer full and partial errors on the same denominator",
          z.And(base,z.Or(full,partial),issue),
          z.And(0<=E,E<u,0<=F,F<u),"QF_NRA")
    prove("Offer denominator identity",z.BoolVal(True),
          z.simplify(C*u-c*U-E-F,som=True)==0,"QF_NRA")
    for role,v,n,absorbed,party in (("retire",h-t,k-r,E,1),("issue",h+d,k+a,F,1),
                                    ("outside",h,k,0,0)):
        shifted = v*C-(n-party)*U
        rhs = (h*c-k*u+party*u-absorbed)*U+v*(E+F)
        prove("Offer numerator identity "+role,z.BoolVal(True),
              z.simplify(shifted*u-rhs,som=True)==0,"QF_NRA")
    # A touched leg absorbs one of the two errors.
    b,V,W,e,f,s = z.Reals("old_remainder units post_raw own_error other_error shifted")
    dom = z.And(u>0,W>0,V>=0,V<=W,0<=e,e<u,0<=f,f<u,0<=b,b<u)
    for name,extra in (("party",u-e),("outside",0)):
        prove("Offer shifted range "+name,z.And(dom,s*u==(b+extra)*W+V*(e+f)),
              z.And(0<=s,s<3*W),"QF_NRA")
    # q is the quotient defined by Positions.contracts.
    y,X,q,n,P = z.Reals("post_product post_oi result agreed party")
    den = z.And(0<W,0<=X,X<=W,V>=0,y==V*X,q*W<=y,y<(q+1)*W,
                s==y-(n-P)*W,0<=s,s<3*W)
    gap = q-n+P
    prove("Offer quotient and exact shifted residual",den,z.And(
          q<V+1,gap*W<=s,s<(gap+1)*W,gap> -1,gap<3),"QF_NRA")
    for i in range(3):
        prove("Offer carry interval "+str(i),z.And(W>0,gap==i,gap*W<=s,s<(gap+1)*W),
              z.And(i*W<=s,s<(i+1)*W),"QF_NRA")
    c,u,r,a,t,d,h,k = z.Ints("c u r a t d h k")
    C,U = c-r+a,u-t+d
    uncut = z.And(words(c,u,r,a,t,d,h,k),u==c,h<=u,k==h,r<=k,t==r,d==a)
    prove("PositionsMove uncut stays exact",uncut,z.And(U==C,h-t==k-r,h+d==k+a,
          z.Implies(u==0,z.And(r==0,k==0,C==a))))
    # A distinct set of outsiders uses the remaining units as a
    # single input to contracts, even after a full retirement.
    x,y,w = z.Ints("retiring receiving outside")
    ledger = z.And(words(x,y,w,c,u,r,a,t,d),u<=RAW,c<=u,x+y+w<=u,
                   t<=x,t+c<=u+r,a<=d,r<=c,U<=RAW)
    prove("OthersKeepTheirs distinct union and unchanged units",ledger,z.And(
          C>=0,C<=U,U<=RAW,w<=U,w<=RAW,(x-t)+(y+d)+w<=U,
          z.Implies(U==0,z.And(w==0,x==t,y==0,d==0,r==c,a==0))))
    prove("Offer zero denominator zero agreed count",z.And(ledger,U==0,
          k>=r,k<=c),z.And(k-r==0,C==0))
    old,new,units = z.Ints("old new units")
    prove("OthersKeepTheirs integer upper bound",z.And(new<units+1,
          new-old> -1,new-old<3),z.And(new>=old,new<=old+2,new<=units))
    n,delta = z.Ints("agreed adjustment")
    prove("Offer integer quotient partition",z.And(delta> -1,delta<3,
          new==n-1+delta),z.And(z.Or(delta==0,delta==1,delta==2),n-1<=new,new<=n+1))


def projected(project):
    # Only the shifted residual (< 3 * RAW) needs to fit in a word.
    # The products used to derive it are unbounded integers above.
    k,r,a,w,s,q = z.Ints("prior removed opened post_units shifted after")
    out = []
    for name,party,extra in (("outside",0,z.And(a==0,r==0)),
                             ("retire",1,a==0),("issue",1,r==0)):
        n = k-r+a
        i = q-n+party
        before = z.And(words(k,r,a,q,w,s),k<=OI,r<=k,n<=OI,w<=RAW,extra)
        cuts = z.Or(*(z.And(i==j,j*w<=s,s<(j+1)*w) for j in range(3)))
        dom = z.And(before,z.If(w==0,z.And(n==0,q==0),cuts))
        out.append(observe(project,"offer_rounding",2,
            dict(removed=r,opened=a,units=w,shifted=s,party=z.IntVal(party)),
            dict(contracts=k),dict(contracts=q),dom,"Offer rounded "+name))
    return out


def verify(project,history):
    bound = {}
    for tag in (11,15,23):
        module,digest = PINS[tag]
        raw = (project/(module.lower()+".root")).read_bytes()
        require(sha256(raw).hexdigest()==digest==history["selectors"][str(tag)]["source_sha256"],
                "rounding input "+str(tag))
        shape(tag,raw.decode("ascii"))
        bound[str(tag)] = digest
    movement()
    sign()
    return dict(targets=TARGETS,source_sha256=bound,contracts=projected(project),
                scope=__doc__,formal_equivalence=False,history_proved=False)
