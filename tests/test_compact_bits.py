"""Exercise the same generated lane loops on independent arithmetic examples."""
from itertools import product
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/"tools")]
from port_compact_bits import compact_bits
from port_offer_scalar import OfferRecords
from test_offer_scalar import execute


def emit():
    return OfferRecords([],"",34)


def run(original,outputs,fixtures,expected):
    before=original.copy()
    small=compact_bits(original)
    assert original==before and len(small)<len(before)
    assert not any(" in 0..63" in s for s in small)
    assert compact_bits(small)==small
    for args in fixtures:
        want=expected(**args)
        for lines in (original,small):
            got=execute((lines,outputs),args)
            assert got==want,(args,want,got)
    return small


def main():
    words=[0,1,2,3,1<<32,1<<63,(1<<64)-1]
    pairs=[dict(a=a,b=b) for a,b in product(words,repeat=2)]
    # A nonzero test is allowed to observe a representative value, even
    # when the OR has three operands and the first and last are both max.
    e=emit()
    first=e.operation("|||","a","b")
    full=e.operation("|||",first,"c")
    yes=e.operation("!=",full,"0")
    no=e.operation("==",full,"0")
    inputs=[dict(p,c=c) for p in pairs for c in (0,1,(1<<64)-1)]
    run(e.lines,[yes,no],inputs,lambda a,b,c:[int(bool(a|b|c)),int(not (a|b|c))])
    # A visible intermediate value prevents the inner optimization.
    mixed=e.lines+[f"let observed:u64 = {first}"]
    reduced=compact_bits(mixed)
    assert sum(" in 0..63" in s for s in reduced)==1
    assert execute((reduced,"observed"),dict(a=5,b=10,c=0))==15
    # Unrelated mask updates, including the most significant bit already
    # set. Both the mask and the full updated numeric word are observed.
    for k in [0,7,63]:
        e=emit()
        x=e.operation("!=","a","0")
        y=e.operation("<","b","3")
        both=e.operation("&&&",x,y)
        bit=e.operation("<<<",both,str(k))
        result=e.operation("|||","a",bit)
        e.lines.append(f"let final_word:u64 = {result}")
        def expected(a,b):
            flag=int(a!=0 and b<3)<<k
            return [flag,a|flag]
        run(e.lines,[bit,"final_word"],pairs,expected)
    # An unconstrained integer is not boolean, even if multiplied by a flag.
    e=emit()
    flag=e.operation("!=","a","0")
    low=e.operation("&&&","b",flag)
    run(e.lines,low,pairs,lambda a,b:b & int(a!=0))
    for weight in ["1","2",str(1<<63),"b"]:
        e=emit()
        word=e.operation("^^^","a",weight)
        zero=e.operation("==",word,"0")
        run(e.lines,zero,pairs,lambda a,b:int(a==(b if weight=="b" else int(weight))))
        visible=e.lines+[f"let observed:u64 = {word}"]
        assert compact_bits(visible)==visible
    # Non-SSA, shared scratch, changed high lane, and a modified inner
    # body must not be mistaken for the generated operation.
    e=emit()
    word=e.operation("|||","a","b")
    e.lines.append(f"require {word} != 0 else 19")
    run(e.lines,word,[dict(a=0,b=0)],lambda a,b:("error",19))
    for edits in [e.lines+[f"{word} = 9"],e.lines+["let escape:u64 = calc3"],
                  e.lines[:10]+[e.lines[10].replace(" + 1"," + 2")]+e.lines[11:],
                  e.lines[:6]+["    require a == 0 else 9"]+e.lines[6:],
                  e.lines[:4]+[e.lines[4].replace("63","62")]+e.lines[5:]]:
        assert edits!=e.lines and compact_bits(edits)==edits
    e=emit()
    e.lines+=["var value:u64 = 0","if a != 0","    value = 1","else","    value = 3","end"]
    word=e.operation("|||","value","b")
    e.lines.append(f"let saved:u64 = {word}")
    assert compact_bits(e.lines)==e.lines
    print("Checked generated numeric and zero-only word operations, nested uses and mutation controls")


if __name__=="__main__":
    main()
