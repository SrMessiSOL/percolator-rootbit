namespace PortWordFixture
def increment (x : UInt64) : UInt64 := UInt64.add x (UInt64.ofNat 1)
def first (x : UInt64) : UInt64 := increment x
def second (x : UInt64) : UInt64 := UInt64.sub (increment (increment x)) (UInt64.ofNat 9)
def quotient (x : UInt64) : UInt64 := UInt64.div x (UInt64.ofNat 3)
def zeroDiv (x : UInt64) : UInt64 := UInt64.div x (UInt64.ofNat 0)
def zeroMod (x : UInt64) : UInt64 := UInt64.mod x (UInt64.ofNat 0)
def rows : List (UInt8 × (UInt64 → UInt64)) :=
  [(7,first),(19,second),(35,quotient),(41,zeroDiv),(44,zeroMod)]
def cases : List UInt64 := [0,1,6,7,8,18446744073709551613,18446744073709551614,18446744073709551615]
end PortWordFixture

run_cmd do
  let env ← getEnv
  let some path ← liftIO (IO.getEnv "ROOTBIT_PORT_EXPORT") | throwError "missing ROOTBIT_PORT_EXPORT"
  liftIO (RootbitPortExport.writeExport env ⟨path ++ "/word-kernel.json"⟩
    ``PortWordFixture.rows (PortWordFixture.rows.map (fun r => r.1.toNat)) "PortWordFixture.")
  let mut results : Array Json := #[]
  for (tag, f) in PortWordFixture.rows do
    for x in PortWordFixture.cases do
      results := results.push (Json.mkObj [("selector", toJson tag.toNat), ("input", toJson x.toNat),
        ("output", toJson (f x).toNat)])
  liftIO (IO.FS.writeFile ⟨path ++ "/word-oracle.json"⟩ ((Json.arr results).compress ++ "\n"))
