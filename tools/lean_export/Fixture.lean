namespace PortExportFixture
def shared (x : UInt64) : UInt64 := x + 1
structure Pair where
  first : UInt64
  second : UInt64
def first (x : UInt64) : UInt64 := (Pair.mk x (shared x)).first
def second (x : UInt64) : UInt64 := (Pair.mk (shared x) x).second
def rows : List (UInt8 × (UInt64 → UInt64)) := [(7,first),(19,second)]
end PortExportFixture

run_cmd do
  let env ← getEnv
  let some path ← liftIO (IO.getEnv "ROOTBIT_PORT_EXPORT") | throwError "missing ROOTBIT_PORT_EXPORT"
  liftIO (RootbitPortExport.writeExport env ⟨path ++ "/fixture-kernel.json"⟩
    ``PortExportFixture.rows (PortExportFixture.rows.map (fun r => r.1.toNat)) "PortExportFixture.")
