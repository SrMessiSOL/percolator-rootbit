import Lean
import Percolator.Core.Program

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
  let j ← if e.getAppFn.isConstOf ``LeanSVM.Verify.DslEvent.verifiedBody && args.size == 4 then do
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

partial def rowTerms (e : Expr) : Except String (List (Expr × Expr)) := do
  if e.isAppOfArity ``List.nil 1 then return []
  unless e.isAppOfArity ``List.cons 3 do
    throw "dispatcher is not an explicit elaborated list"
  let args := e.getAppArgs
  let pair := args[1]!
  unless pair.isAppOfArity ``Prod.mk 4 do
    throw "dispatcher row is not an elaborated pair"
  let fields := pair.getAppArgs
  return (fields[2]!,fields[3]!) :: (← rowTerms args[2]!)

def definition (env : Environment) (n : Name) : Except String (Expr × Expr) :=
  match env.find? n with
  | some (.defnInfo d) => .ok (d.type,d.value)
  | _ => .error ("expected transparent definition: " ++ toString n)

-- Domain closures contain transparent definitions. Opaque and theorem
-- bodies are never silently treated as executable. External library
-- constants remain explicit unresolved references.
partial def closeDomain (env : Environment) (prefix : String) : StateM Graph Unit := do
  let mut visited : Std.HashSet Name := {}
  let mut i := 0
  while i < (← get).references.size do
    let n := (← get).references[i]!
    i := i+1
    if !(toString n).startsWith prefix || visited.contains n then continue
    visited := visited.insert n
    let j ← match env.find? n with
      | some (.defnInfo d) => do
        let t ← intern d.type
        let b ← intern d.value
        pure (Json.mkObj [("name",toJson (toString n)),("type",toJson t),("body",toJson b)])
      | some c => do
        let t ← intern c.type
        pure (Json.mkObj [("name",toJson (toString n)),("type",toJson t),("body",Json.null)])
      | none =>
        pure (Json.mkObj [("name",toJson (toString n)),("type",Json.null),("body",Json.null)])
    modify fun s => { s with declarations := s.declarations.push j }

def emit (env : Environment) (dispatcher : Name) (opcodes : List Nat) (prefix : String) :
    Except String Json := do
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
    closeDomain env prefix
    return (t,r,out)
  let ((t,r,out),state) := job.run {}
  return Json.mkObj [("schema",toJson (1 : Nat)),("dispatcher",toJson (toString dispatcher)),
    ("domainPrefix",toJson prefix),("type",toJson t),("body",toJson r),
    ("rows",Json.arr out),("nodes",Json.arr state.nodes),("declarations",Json.arr state.declarations)]

def writeExport (env : Environment) (path : System.FilePath) (dispatcher : Name)
    (opcodes : List Nat) (prefix : String) : IO Unit := do
  match emit env dispatcher opcodes prefix with
  | .error e => throw (IO.userError e)
  | .ok j => IO.FS.writeFile path (j.compress ++ "\n")

end RootbitPortExport

namespace PortExportFixture
def shared (x : UInt64) : UInt64 := x + 1
def first (x : UInt64) : UInt64 := shared x
def second (x : UInt64) : UInt64 := shared (shared x)
def rows : List (UInt8 × (UInt64 → UInt64)) := [(7,first),(19,second)]
end PortExportFixture

run_cmd do
  let env ← getEnv
  let some path ← liftIO (IO.getEnv "ROOTBIT_PORT_EXPORT") | throwError "missing ROOTBIT_PORT_EXPORT"
  liftIO (RootbitPortExport.writeExport env ⟨path ++ "/core-kernel.json"⟩
    ``Percolator.Core.rows (Percolator.Core.rows.map (fun r => r.1.toNat)) "Percolator.")
  liftIO (RootbitPortExport.writeExport env ⟨path ++ "/fixture-kernel.json"⟩
    ``PortExportFixture.rows (PortExportFixture.rows.map (fun r => r.1.toNat)) "PortExportFixture.")
