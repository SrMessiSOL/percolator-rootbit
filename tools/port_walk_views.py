"""Lower PassedWalk record projections and Write chains.

Every load is snapshotted before running callbacks. A paired view addresses
an adjacent UInt64 by physical offset. A virtual packed word may only be
copied back unchanged or updated with setByte on an exposed byte field.
"""
import re
from port_cli import WIDTH, numeric_constant, require
from port_records import full, identifier
from port_walk import one


def declaration(src,name,kind="def"):
    match=one(r"^"+kind+" "+re.escape(name)+r"\b([\s\S]*?)(?=^def |^structure |^@\[|^end )",src)
    return " ".join(match[1].split())


def fields(src,record):
    raw=declaration(src,record,"structure")
    require(raw.startswith("where "),"expected a structure")
    raw=raw[6:]
    result={}
    while raw:
        m=re.match(r"(?:\(([\w ]+) : (\w+)\)|(\w+) : (\w+))(?: |$)",raw)
        require(m,"unrecognized structure member")
        for name in (m[1] or m[3]).split():
            require(name not in result,"repeated member")
            result[name]=m[2] or m[4]
        raw=raw[m.end():]
    return result


def value(x):
    require(isinstance(x,str) and re.fullmatch(r"[a-zA-Z_]\w*|\d+",x),"expected scalar binding")
    return x


class Layout:
    def __init__(self,emit,w,types,profile):
        self.emit,self.w,self.types,self.profile=emit,w,types,profile
        self.row=w["row"]
        self.child=w["child"]
        self.market=identifier(profile["names"][self.child])
        self.account=identifier(profile["names"][w["header"]])
        self.aliases=profile["layout"][self.child]["fields"]
        self.snapshots,self.packed={},{}
        self.constants=emit.walk_constants

    def field(self,ref,rec,kind):
        m=full(r"Rec\."+re.escape(rec)+r"\.(?P<field>\w+)Off",ref,"typed offset")
        offsets=[off for name,ty,off in self.types[rec][2] if name==m["field"] and ty==kind]
        require(len(offsets)==1,"bad record projection "+ref)
        return offsets[0]

    def member(self,at,kind):
        names=[name for name,ty,pos in self.types[self.child][2] if pos==at and ty==kind]
        require(len(names)==1,"no typed field at offset "+str(at))
        name=names[0]
        alias="magic" if name=="magic" else self.aliases.get(name)
        return self.market+"."+identifier(alias)

    def bind(self,text,mutable=False):
        name=self.emit.fresh()
        cmd="var" if mutable else "let"
        self.emit.lines.append(f"{cmd} {name}:u64 = {text}")
        return name

    def choose(self,test,yes,no):
        result=self.bind(value(no),True)
        self.emit.lines.extend(["if "+test,f"    {result} = {value(yes)}","end"])
        return result

    def read(self,at,kind):
        key=at,kind
        if key not in self.snapshots:
            name=self.member(at,kind)
            self.snapshots[key]=self.bind(name if kind=="u64" else f"u64({name})")
        return self.snapshots[key]

    def word(self,at):
        require(at==0,"only the leading packed word is supported")
        if at not in self.packed:
            end=at
            for _,ty,pos in self.types[self.child][2]:
                if at<=pos<at+8:
                    require(pos==end and ty in ("u8","u16","u32","u64"),"non-scalar packed field")
                    self.member(pos,ty)
                    end+=WIDTH[ty]
            require(end==at+8,"incomplete packed word")
            self.packed[at]=self.market+".word"+str(at)
        return self.packed[at]


def view(emit,src,w,types,profile):
    """Return the account view and row view in the environment of this pass."""
    layout=Layout(emit,w,types,profile)
    emit.walk_layout=layout
    row=full(r": View Rec\."+re.escape(w["row"])+r"\.size\.toNat "+re.escape(w["item"])+
             r" := do return ⟨(?P<values>[^⟩]+)⟩",declaration(src,w["rowView"]),"row view")
    members=fields(src,w["item"])
    record={}
    for (name,kind),raw in zip(members.items(),row["values"].split(", "),strict=True):
        read=full(r"← View\.u(?P<width>8|64) (?P<ref>[\w.]+)",raw,"row load")
        width=read["width"]
        require(kind=="UInt"+width,"row projection width")
        at=layout.field(read["ref"],w["row"],"u"+width)
        record[name]=layout.bind(f"load{width}({layout.account}, base + {at})")

    acc=full(r"\((?P<arg>\w+) : "+re.escape(w["item"])+r"\) : View Rec\."+re.escape(w["child"])+
             r"\.size\.toNat "+re.escape(w["snap"])+r" := do (?P<body>.+)",
             declaration(src,w["accView"]),"passed account view")
    env={acc["arg"]:record}
    tokens=re.findall(r":=|==|!=|[\w.]+|\S",acc["body"])
    def take(wanted=None):
        require(tokens and (wanted is None or tokens[0]==wanted),"missing view token "+str(wanted))
        return tokens.pop(0)

    def lookup(name):
        key,*path=name.split(".")
        if name.isdecimal():
            require(int(name)<2**64,"literal too wide")
            return str(int(name))
        if name in ("true","false"):
            return "1" if name=="true" else "0"
        if key not in env:
            require(name.isupper(),"unbound view variable "+name)
            return str(numeric_constant(layout.constants,name))
        val=env[key]
        for part in path:
            require(isinstance(val,dict) and part in val,"bad view projection")
            val=val[part]
        return val

    def projection():
        opcode=take()
        if opcode=="View.pair":
            other=value(atom())
            at=layout.field(take(),w["child"],"u64")
            return layout.choose(f"{other} != 0",layout.read(at+8,"u64"),layout.read(at,"u64"))
        require(opcode in ("View.u8","View.u16","View.u32","View.u64"),"unknown projection")
        kind=opcode.split(".")[1]
        ref=take()
        if ref.isdecimal():
            require(kind=="u64","unsupported fixed width")
            return layout.word(int(ref))
        return layout.read(layout.field(ref,w["child"],kind),kind)

    def atom():
        n=take()
        if n not in env and n in emit.defs:
            params,ret,_=emit.defs[n]
            require(ret=="UInt64" and params and all(t=="UInt64" for _,t in params),"unsupported view helper")
            return emit.call(n,[value(atom()) for _ in params])
        if n=="←":
            return projection()
        if n=="!":
            return layout.choose(value(atom())+" == 0","1","0")
        if n=="(":
            out=expr()
            take(")")
            if tokens and tokens[0]==".toUInt64":
                take()
                value(out)
            return out
        if n=="if":
            cond=value(expr())
            take("then")
            a=expr()
            take("else")
            b=expr()
            return layout.choose(cond+" != 0",a,b)
        if n=="{":
            result={}
            while tokens and tokens[0]!="}":
                name=identifier(take())
                require(name not in result,"duplicate view field")
                if tokens and tokens[0]==":=":
                    take()
                    result[name]=expr()
                else:
                    result[name]=lookup(name)
                if tokens and tokens[0]==",":
                    take()
            take("}")
            return result
        return lookup(n)

    def expr():
        val=atom()
        if tokens and tokens[0] in ("==","!="):
            op=take()
            right=atom()
            return layout.choose(f"{value(val)} {op} {value(right)}","1","0")
        return val

    while tokens and tokens[0]=="let":
        take()
        name=identifier(take())
        require(name not in env,"view shadowing")
        op=take()
        require(op in (":=","←"),"view binder")
        env[name]=projection() if op=="←" else expr()
    take("return")
    account=expr()
    require(not tokens and isinstance(account,dict) and account.keys()==fields(src,w["snap"]).keys(),
            "account view arity or suffix")
    return account,record


def chain(src,w,name,continuation=False):
    """A typed .put chain ending in .nil or the caller's continuation."""
    header=r"\((?P<arg>\w+) : "+re.escape(w["out"])+r"\) "
    if continuation:
        header+=r"\((?P<next>\w+) : Writes\) "
    decl=full(header+r": Writes := (?P<raw>.+)",declaration(src,name),"Writes callback")
    raw=decl["raw"]
    tail=" "+decl.get("next",".nil")
    require(raw.endswith(tail),"bad Writes terminator")
    body=raw[:-len(tail)]
    local=re.escape(decl["arg"])
    indices={}
    while body.startswith("let "):
        m=re.match(r"let (\w+) : UInt64 := if "+local+r"\.(\w+) == (\w+) then (\d+) else (\d+) ",body)
        require(m and m[1] not in indices,"unsupported conditional field offset")
        indices[m[1]]=(m[2],m[3],int(m[4]),int(m[5]))
        body=body[m.end():]
    stores=[]
    for part in body.split(" <| "):
        m=full(r"\.put (?P<at>\d+|[\w.]+|\([\w.]+ \+ \w+\)) "+local+r"\.(?P<key>\w+)",part,"word write")
        stores.append((m["at"],m["key"]))
    return indices,stores


def write(emit,src,w,profile,writer,more,outputs):
    """Emit market and selected row stores only after the complete callback."""
    layout=emit.walk_layout
    require(layout.w==w and layout.profile==profile,"mismatched Walk pass")
    kinds=fields(src,w["out"])
    require(outputs.keys()==kinds.keys() and kinds[w["clear"]]=="Bool","callback result fields")
    def output(name,kind="UInt64"):
        require(kinds.get(name)==kind,"wrong output type "+name)
        return value(outputs[name])

    # Unconditional fixed writes, followed by any paired writes. Refuse
    # overlapping offsets even when only one branch would collide.
    fixed,paired=set(),[]
    condition=None
    def assign(at,kind,v):
        width=WIDTH[kind]
        require(fixed.isdisjoint(range(at,at+width)),"overlapping writes")
        fixed.update(range(at,at+width))
        emit.lines.append(f"{layout.member(at,kind)} = {v}")

    for name,extended in [(writer,True)]+([(more,False)] if more else []):
        indices,stores=chain(src,w,name,extended)
        used=set()
        for address,key in stores:
            if address.isdecimal():
                at=int(address)
                require(kinds.get(key)=="UInt64" and at in layout.packed,"unknown packed destination")
                original=layout.packed[at]
                expr=outputs[key]
                if expr==original:
                    continue
                require(isinstance(expr,tuple) and len(expr)==4 and expr[:2]==("setByte",original),
                        "unsupported packed update")
                byte,raw=expr[2:]
                require(str(byte).isdecimal() and 0<=int(byte)<8,"invalid byte index")
                assign(at+int(byte),"u8",f"u8({value(raw)})")
            elif address.startswith("("):
                dest=full(r"\((?P<field>[\w.]+) \+ (?P<index>\w+)\)",address,"paired write")
                at=layout.field(dest["field"],w["child"],"u64")
                index=dest["index"]
                require(index in indices,"missing offset binder")
                used.add(index)
                source,test,yes,no=indices[index]
                require({yes,no}=={0,8},"nonadjacent paired store")
                lhs=output(source,"UInt8")
                rhs=int(test) if test.isdecimal() else numeric_constant(layout.constants,test)
                require(0<=rhs<256,"comparison too wide")
                predicate=f"{lhs} == {rhs}"
                require(condition is None or condition==predicate,"inconsistent paired decisions")
                condition=predicate
                paired.append((at+yes,at+no,output(key)))
            else:
                assign(layout.field(address,w["child"],"u64"),"u64",output(key))
        require(used==set(indices),"unused offset binder")
    if paired:
        emit.lines.append("if "+condition)
        for branch in (0,1):
            if branch:
                emit.lines.append("else")
            visited=fixed.copy()
            for entry in paired:
                at=entry[branch]
                require(visited.isdisjoint(range(at,at+8)),"overlapping paired writes")
                visited.update(range(at,at+8))
                emit.lines.append(f"    {layout.member(at,'u64')} = {entry[2]}")
        emit.lines.append("end")

    # clear means zero the entire selected row. Otherwise execute precisely
    # recWords, with no writes outside the row or to unselected rows.
    row=w["row"]
    size=layout.types[row][3]
    require(size>0 and size%8==0,"unaligned row size")
    indices,stores=chain(src,w,w["recWords"])
    require(not indices,"dynamic row update unsupported")
    clear=output(w["clear"],"Bool")
    zero=emit.fresh()
    target=layout.account
    emit.lines.extend([f"if {clear} == 1",f"    for {zero} in 0..{size//8}",
                       f"        store64(tail({target}), offset + {zero} * 8, 0)","    done","else"])
    seen=set()
    for address,key in stores:
        at=layout.field(address,row,"u64")
        require(at not in seen and at%8==0,"duplicate or unaligned row store")
        seen.add(at)
        emit.lines.append(f"    store64(tail({target}), offset + {at}, {output(key)})")
    emit.lines.append("end")
