run_cmd do
  let env ← getEnv
  let some path ← liftIO (IO.getEnv "ROOTBIT_PORT_EXPORT") | throwError "missing ROOTBIT_PORT_EXPORT"
  liftIO (RootbitPortExport.writeExport env ⟨path ++ "/core-kernel.json"⟩
    ``Percolator.Core.rows (Percolator.Core.rows.map (fun r => r.1.toNat)) "Percolator.")
