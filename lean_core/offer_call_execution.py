"""Compose the checked OfferCall cuts in a single partial-state program.

A state contains the complete register file, selected group member, both
byte tables, wire, clock and external return stream. A failed transition
has no successor. Sequence threads the resulting state, if uses one branch,
and a for body threads that state through each row, in order. The two
machines share source operations (including their implicit errors), not
the explicit admission predicates. Compare on the same state at each cut.

A scalar cut is substituted only when the corresponding successful and
refused checks were proved for the contiguous source window. Otherwise
keep the actual checked evaluations and compare that individual guard on
its operands. This proves guard substitution in a common source semantics.
It does not derive the callbacks from Lean or execute the external matcher.
"""
import ast
from collections import Counter
from hashlib import sha256
import json
import operator
import re

import z3 as z
from backing_invariants import MAX, require, words

OPS = (("==",operator.eq),("!=",operator.ne),("<",operator.lt),
       ("<=",operator.le),(">",operator.gt),(">=",operator.ge))

# This registry lives only during one sequential verification of a selector.
_fragments = {}
_windows = []


def begin():
    _fragments.clear()
    _windows.clear()


def remember(p,body):
    # Keep the object alive so that unrelated equal-looking Z3 terms
    # cannot accidentally reuse the identity of this particular proof.
    _fragments[id(p.ok)] = (p.ok,tuple(body))
    return p


def proved(accepted,report):
    if id(accepted) in _fragments:
        term,body = _fragments[id(accepted)]
        require(term is accepted and report["admission_checked"],"unproved scalar cut")
        _windows.append((body,report["label"]))


def atoms(project,compare):
    # These inputs are schematic operands of an instruction, universally
    # quantified in the proof. The linked program uses expression reads
    # from its current state, never caller-chosen values for temporaries.
    left,right = z.Ints("site_left site_right")
    reports = []
    for index,(relation,test) in enumerate(OPS):
        reports.append(compare(project,"offer_call_relation",0,
            dict(relation=z.IntVal(index),right=right),dict(left=left),words(left,right),
            test(left,right),"Offer operand "+relation))
    reports.append(compare(project,"offer_call_key",1,dict(expected=right),dict(exchange=left),
        z.And(0<=left,left<2**256,0<=right,right<2**256),left==right,"Offer market DEX key"))
    return reports


def spans(lines,checks):
    # Match exact windows after alpha-renaming. Fragments with missing
    # intermediate lines or abstracted quotients stay at instruction level.
    # The entry check separately renames decoded fields and key probes.
    reports = {c["label"]:c for c in checks}
    entry = next(s for s in reports if s.endswith(" fixed roles and wire"))
    start = next(i for i,s in enumerate(lines) if s.startswith("require tag == "))
    stop = next(i for i,s in enumerate(lines) if s.startswith("require wire_len()"))+1
    windows = {start:(stop,entry)}
    views = [lines]+[[s.replace(prefix,"calc") for s in lines]
                     for prefix in ("finishcalc","fn2_calc")]
    for body,label in _windows:
        if label==entry or not any(s.startswith("require ") for s in body):
            continue
        locations = {i for view in views for i,s in enumerate(view) if s==body[0]
                     and tuple(view[i:i+len(body)])==body}
        if len(locations)!=1:
            continue
        i, = locations
        j = i+len(body)
        if any(i<b and a<j for a,(b,_) in windows.items()):
            continue
        require(reports[label]["admission_checked"],label)
        windows[i] = j,label
    require(len(windows)>=6,"insufficient contiguous callback checks")
    return windows


def control_laws():
    # Partial-state transformer laws. Any state update (including a CPI
    # with changed context or a failure) may be used as a continuation.
    # No premise requires a call, a callback or a particular row to pass.
    state = z.DeclareSort("OfferExecutionState")
    result = z.Datatype("OfferExecutionResult")
    result.declare("reject")
    result.declare("next_state",("state",state))
    outcome = result.create()
    a,b = z.Consts("offer_source offer_projection",outcome)
    f,g = (z.Function(name,state,outcome) for name in ("continuation","branch"))
    test = z.Function("branch_condition",state,z.BoolSort())

    def bind(x,step):
        return z.If(outcome.is_reject(x),outcome.reject,step(outcome.state(x)))

    def branch(s):
        return z.If(test(s),f(s),g(s))

    def prove(label,premise,statement):
        solver = z.Solver()
        solver.set(timeout=10000)
        solver.add(premise)
        require(solver.check()==z.sat,label+" premises")
        solver.add(z.Not(statement))
        require(solver.check()==z.unsat,label)

    prove("Offer control sequence and selected branch",a==b,
          z.And(bind(a,f)==bind(b,f),bind(a,branch)==bind(b,branch),
                bind(outcome.reject,f)==outcome.reject))
    # The induction step above works for any continuation, so it also
    # works for each row-dependent transition and the following phase.
    for i in range(16):
        step = z.Function("row_"+str(i),state,outcome)
        a,b = bind(a,step),bind(b,step)
    prove("Offer control all bounded rows",
          z.Const("offer_source",outcome)==z.Const("offer_projection",outcome),a==b)


class Link:
    """Validate a structured simulation certificate against the pinned text."""

    def __init__(self,source,tag,checks,classified):
        self.tag = tag
        self.lines = [s.strip() for s in source.splitlines()]
        self.cuts = spans([s.replace("step_fn2_calc","calc") for s in self.lines],checks)
        self.report = {c["label"]:c for c in checks}
        self.tags = {i-1:stage for stage,indices in classified.items() for i in indices}
        self.used,self.counters,self.loops = {},Counter(),[]
        self.group = "takeover_books" if tag==15 else "trade_books"
        self.constants = {"tag",self.group}
        self.start = min(self.cuts)
        for line in self.lines[:self.start]:
            if line.startswith("account "):
                self.constants.add(line.split()[1])

    def record(self,i,label):
        require(i not in self.used and self.report[label]["admission_checked"],
                ("unlinked gate",i,label))
        self.used[i] = label

    def atomic(self,i):
        # The operand subexpressions are evaluated in the current frame
        # by the same checked semantics on both sides, before comparison.
        m = re.fullmatch(r"require (.+?) (==|!=|<=|>=|<|>) (.+) else \d+",self.lines[i])
        require(m is not None,"unparsed comparison")
        left,op,right = m.groups()
        stage = self.tags[i]
        if stage in ("add","subtract","divisor"):
            code = ("add","subtract","divisor").index(stage)+1
            label = f"Offer {self.tag} checked arithmetic {code}"
            # At a sum site the right operand of the native addition is
            # the subtrahend in MAX - operand, not the remaining room.
            if stage=="add":
                require(op=="<=" and right.startswith(f"{MAX} - "),"unbound addition")
                right = right.split(" - ")[1]
            elif stage=="divisor":
                require(op=="!=" and right=="0","unbound divisor")
                left,right = "0",left  # unchanged scratch word, divisor operand
            else:
                require(op==">=","unbound debit")
        elif stage=="narrow":
            require(right==f"u128({MAX})" and op=="<=","narrowing predicate")
            label = f"Offer {self.tag} narrowing"
        elif left=="market.exchange":
            require(op=="==" and right=="dex.key","market key")
            label = "Offer market DEX key"
        else:
            require(not any(s in left+right for s in (".exchange",".holder",".owner",
                         ".matcher",".key","u128(")),"unsupported comparison width")
            label = "Offer operand "+op
        self.record(i,label)
        return ("guard",i,label,left,right)

    def reads(self,expression,names):
        # No supplied callback register or intermediate admission marker.
        # Every scalar name must come from an account, the wire, a loop
        # binding or an earlier declaration in this live lexical frame.
        primitives = {"wire_len","data_len","len","clock_slot","load8","load64",
            "key_matches","key_word","wire8","wire64","tail","is_zero","store64",
            "invoke","owner_program","write","read","prefix_words","u128","u64"}
        body = ast.parse(expression,mode="eval")
        for node in ast.walk(body):
            if isinstance(node,ast.Name):
                require(node.id in names or node.id in primitives,("unbound name",node.id,expression))

    def sequence(self,i,names):
        # Each child starts with the previous child's post-state. Following
        # nodes never run on the reject result. A loop iterator is local,
        # while stores and assignments to outer variables are carried.
        nodes = []
        while i<len(self.lines):
            line = self.lines[i]
            if line in ("else","end","done"):
                break
            start = i
            if line.startswith("for "):
                m = re.fullmatch(r"for (\w+) in 0\.\.(.+)",line)
                require(m is not None,"loop")
                iterator,limit = m.groups()
                require(limit in ("8","12",f"len({self.group})"),"unsupported bound")
                group = limit.startswith("len(")
                scope = names|{iterator}
                if group:
                    scope.add("market")
                self.loops.append(iterator)
                body,i = self.sequence(i+1,scope)
                require(self.lines[i]=="done","unterminated loop")
                nodes.append(("fold",start,iterator,limit,body))
            elif line.startswith("if "):
                self.reads(line[3:],names)
                yes,i = self.sequence(i+1,names.copy())
                no = []
                if self.lines[i]=="else":
                    no,i = self.sequence(i+1,names.copy())
                require(self.lines[i]=="end","unterminated branch")
                nodes.append(("branch",start,line[3:],yes,no))
            elif line.startswith("require "):
                self.reads(line[8:].rsplit(" else ",1)[0],names)
                nodes.append(("test",i,line))
            elif line.startswith(("var ","let ")):
                lhs,rhs = line.split(" = ",1)
                self.reads(rhs,names)
                names.add(lhs.split()[1].split(":")[0])
                nodes.append(("declare",i,line))
            elif line.startswith(("store64(","invoke(")):
                self.reads(line,names)
                nodes.append(("invoke" if line.startswith("invoke(") else "store",i,line))
            elif " = " in line:
                lhs,rhs = line.split(" = ",1)
                self.reads(lhs,names)
                self.reads(rhs,names)
                nodes.append(("assign",i,line))
            else:
                require(line=="accept" and i==len(self.lines)-1,"unmodeled operation "+line)
                nodes.append(("accept",i))
            self.counters[nodes[-1][0]] += 1
            i += 1
        return nodes,i

    def link(self,nodes,stop):
        # Keep all common state transformers. A whole-window certificate
        # may replace only complete siblings, never part of a branch body.
        result = []
        starts = {n[1]:j for j,n in enumerate(nodes)}
        starts[stop] = len(nodes)
        j = 0
        while j<len(nodes):
            node = nodes[j]
            op,i = node[:2]
            if i in self.cuts:
                end,label = self.cuts[i]
                require(end in starts,("cut crosses control boundary",label))
                for k in range(i,end):
                    if k in self.tags:
                        self.record(k,label)
                # On success run the same value updates, without another
                # external action. On failure discard the local state.
                require(not any(self.lines[k].startswith(("store64(","invoke(","for "))
                                for k in range(i,end)),"impure scalar cut")
                result.append(("checked",i,end,label,nodes[j:starts[end]]))
                j = starts[end]
                continue
            if op=="test":
                result.append(self.atomic(i))
            elif op=="fold":
                boundary = nodes[j+1][1] if j+1<len(nodes) else stop
                result.append((*node[:-1],self.link(node[-1],boundary-1)))
            elif op=="branch":
                boundary = nodes[j+1][1] if j+1<len(nodes) else stop
                left,right = node[-2:]
                first_end = right[0][1]-1 if right else boundary-1
                result.append((*node[:-2],self.link(left,first_end),self.link(right,boundary-1)))
            else:
                if op=="invoke":
                    require(self.tag==23 and self.report[
                        "Offer 23 external return and reply"]["admission_checked"],
                        "uncovered matcher return")
                result.append(node)
            j += 1
        return result

    def normalize(self,nodes):
        # Expand proved checks back to their source predicates, carrying
        # the same post-state transformer on the success edge. Check the
        # full control tree, including assignment order and both branches.
        source = []
        for node in nodes:
            op,i = node[:2]
            if op=="checked":
                _,_,end,label,updates = node
                require(self.cuts[i]==(end,label) and self.report[label]["admission_checked"],
                        "unchecked region")
                source.extend(updates)
            elif op=="guard":
                _,_,label,left,right = node
                if label.endswith("checked arithmetic 1"):
                    cond = f"{left} <= {MAX} - {right}"
                elif label.endswith("checked arithmetic 2"):
                    cond = f"{left} >= {right}"
                elif label.endswith("checked arithmetic 3"):
                    require(left=="0","bad divisor scratch")
                    cond = f"{right} != 0"
                elif label.endswith(" narrowing"):
                    cond = f"{left} <= u128({MAX})"
                elif label=="Offer market DEX key":
                    cond = f"{left} == {right}"
                else:
                    require(label.startswith("Offer operand "),label)
                    cond = f"{left} {label.removeprefix('Offer operand ')} {right}"
                code = self.lines[i].rsplit(" else ",1)[1]
                source.append(("test",i,f"require {cond} else {code}"))
            elif op=="fold":
                source.append((*node[:-1],self.normalize(node[-1])))
            elif op=="branch":
                source.append((*node[:-2],self.normalize(node[-2]),self.normalize(node[-1])))
            else:
                source.append(node)
        return source

    def run(self):
        original,end = self.sequence(self.start,self.constants.copy())
        require(end==len(self.lines) and self.loops==["slot_no","market_index","search",
            "fill_index","search","finishrow","finish0clear","finish1clear",
            "finish0index","finish1index"],"unexpected OfferCall schedule")
        linked = self.link(original,end)
        require(self.normalize(linked)==original,"different state or control flow")
        require(set(self.used)==set(self.tags) and self.counters["test"]==len(self.used),
                "unlinked source guard")
        require(self.counters["invoke"]==int(self.tag==23),"invocation count")
        return dict(instructions=dict(self.counters),loops=self.loops,guards=len(self.used),
                    cut_labels=[label for _,label in self.cuts.values()],
                    ordered_guards={str(i+1):self.used[i] for i in sorted(self.used)},
                    certificate_sha256=sha256(json.dumps(linked).encode()).hexdigest())
