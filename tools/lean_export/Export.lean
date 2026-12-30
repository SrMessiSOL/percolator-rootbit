import Lean

/- Export the elaborated environment, never a parser over source text.
   This is an interchange artifact for Rootbit Port, not an executable
   language nor a certificate for a Rootbit ELF. -/
open Lean Elab Command

namespace RootbitPortExport

structure Graph where
  nodes : Array Json := #[]
  ids : Std.HashMap Expr Nat := {}
  references : Array Name := #[]
  declarations : Array Json := #[]
  constructors : Array Json := #[]

private def node (kind : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", toJson kind) :: fields)

private def infos (info : BinderInfo) : Json := toJson (reprStr info)

-- Preserve kernel expression structure, indices, types and constants.
-- Omit only the verifiedBody equality proof, retaining type/body/spec.
-- The imported .olean was checked by Lean; this is not a proof object.
partial def intern (e : Expr) : StateM Graph Nat := do
  if let some i := (← get).ids[e]? then
    return i
  let args := e.getAppArgs
  let j ← if e.getAppFn.isConstOf `LeanSVM.Verify.DslEvent.verifiedBody && args.size == 4 then do
      let ty ← intern args[0]!
      let body ← intern args[1]!
      let spec ← intern args[2]!
      pure (node "verifiedBody" [("type",toJson ty),("body",toJson body),("spec",toJson spec),
        ("proofOmitted",toJson true)])
    else
      match e with
      | .bvar i => pure (node "bvar" [("index",toJson i)])
      | .fvar f => pure (node "fvar" [("name",toJson (toString f.name))])
      | .mvar m => pure (node "mvar" [("name",toJson (toString m.name))])
      | .sort l => pure (node "sort" [("level",toJson (reprStr l))])
      | .const n ls => do
        modify fun s => { s with references := s.references.push n }
        pure (node "const" [("name",toJson (toString n)),("levels",toJson (ls.map reprStr))])
      | .app f a => do
        let fi ← intern f
        let ai ← intern a
        pure (node "app" [("fn",toJson fi),("arg",toJson ai)])
      | .lam n t b bi => do
        let ti ← intern t
        let bi' ← intern b
        pure (node "lam" [("name",toJson (toString n)),("type",toJson ti),("body",toJson bi'),("binder",infos bi)])
      | .forallE n t b bi => do
        let ti ← intern t
        let bi' ← intern b
        pure (node "forall" [("name",toJson (toString n)),("type",toJson ti),("body",toJson bi'),("binder",infos bi)])
      | .letE n t v b nondep => do
        let ti ← intern t
        let vi ← intern v
        let bi ← intern b
        pure (node "let" [("name",toJson (toString n)),("type",toJson ti),("value",toJson vi),("body",toJson bi),("nondep",toJson nondep)])
      | .lit (.natVal n) => pure (node "nat" [("value",toJson (toString n))])
      | .lit (.strVal x) => pure (node "string" [("value",toJson x)])
      | .mdata _ b => do
        let bi ← intern b
        pure (node "metadata" [("body",toJson bi)])
      | .proj n i b => do
        let bi ← intern b
        pure (node "proj" [("name",toJson (toString n)),("index",toJson i),("body",toJson bi)])
  let i := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push j, ids := s.ids.insert e i }
  return i

partial def stripMetadata (e : Expr) : Expr :=
  match e with
  | .mdata _ b => stripMetadata b
  | _ => e

partial def rowTerms (raw : Expr) : Except String (List (Expr × Expr)) := do
  let e := stripMetadata raw
  if e.isAppOfArity ``List.nil 1 then return []
  unless e.isAppOfArity ``List.cons 3 do
    throw "dispatcher is not an explicit elaborated list"
  let args := e.getAppArgs
  let pair := stripMetadata args[1]!
  unless pair.isAppOfArity ``Prod.mk 4 do
    throw "dispatcher row is not an elaborated pair"
  let fields := pair.getAppArgs
  return (stripMetadata fields[2]!,stripMetadata fields[3]!) :: (← rowTerms args[2]!)

def definition (env : Environment) (n : Name) : Except String (Expr × Expr) :=
  match env.find? n with
  | some (.defnInfo d) => .ok (d.type,d.value)
  | _ => .error ("expected transparent definition: " ++ toString n)

-- Domain closures contain transparent definitions. Opaque and theorem
-- bodies are never silently treated as executable. External library
-- constants remain explicit unresolved references.
partial def closeDomain (env : Environment) (domainPrefix : String) : StateM Graph Unit := do
  let mut visited : Std.HashSet Name := {}
  let mut i := 0
  while i < (← get).references.size do
    let n := (← get).references[i]!
    i := i+1
    if !((toString n).startsWith domainPrefix) || visited.contains n then continue
    visited := visited.insert n
    let j ← match env.find? n with
      | some (.defnInfo d) => do
        let t ← intern d.type
        let b ← intern d.value
        pure (Json.mkObj [("name",toJson (toString n)),("type",toJson t),("body",toJson b)])
      | some (.ctorInfo c) => do
        let t ← intern c.type
        modify fun s => { s with constructors := s.constructors.push (Json.mkObj
          [("name",toJson (toString n)),("inductive",toJson (toString c.induct)),
           ("parameters",toJson c.numParams),("fields",toJson c.numFields),("type",toJson t)]) }
        pure (Json.mkObj [("name",toJson (toString n)),("type",toJson t),("body",Json.null)])
      | some c => do
        let t ← intern c.type
        pure (Json.mkObj [("name",toJson (toString n)),("type",toJson t),("body",Json.null)])
      | none =>
        pure (Json.mkObj [("name",toJson (toString n)),("type",Json.null),("body",Json.null)])
    modify fun s => { s with declarations := s.declarations.push j }

def emit (env : Environment) (dispatcher : Name) (opcodes : List Nat) (domainPrefix : String) :
    Except String (Json × Json) := do
  let (ty,body) ← definition env dispatcher
  let rows ← rowTerms body
  unless rows.length == opcodes.length do throw "elaborated rows and evaluated opcode count differ"
  let job : StateM Graph (Nat × Nat × Array Json) := do
    let t ← intern ty
    let r ← intern body
    let mut out := #[]
    for ((tag,entry), opcode) in rows.zip opcodes do
      let tg ← intern tag
      let en ← intern entry
      out := out.push (Json.mkObj [("selector",toJson opcode),("tagTerm",toJson tg),("entry",toJson en)])
    closeDomain env domainPrefix
    return (t,r,out)
  let ((t,r,out),state) := job.run {}
  let graph := Json.mkObj [("schema",toJson (1 : Nat)),("dispatcher",toJson (toString dispatcher)),
    ("domainPrefix",toJson domainPrefix),("type",toJson t),("body",toJson r),
    ("rows",Json.arr out),("nodes",Json.arr state.nodes),("declarations",Json.arr state.declarations)]
  let constructors := Json.mkObj [("schema",toJson (1 : Nat)),("dispatcher",toJson (toString dispatcher)),
    ("constructors",Json.arr state.constructors)]
  return (graph,constructors)

def writeExport (env : Environment) (path : System.FilePath) (dispatcher : Name)
    (opcodes : List Nat) (domainPrefix : String) : IO Unit := do
  match emit env dispatcher opcodes domainPrefix with
  | .error e => throw (IO.userError e)
  | .ok (j,ctors) => do
    IO.FS.writeFile path (j.compress ++ "\n")
    IO.FS.writeFile ⟨path.toString ++ ".constructors.json"⟩ (ctors.compress ++ "\n")

end RootbitPortExport

