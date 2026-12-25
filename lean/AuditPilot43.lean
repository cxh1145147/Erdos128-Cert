import Erdos128.Pilot43

#check Erdos128.slice9_265_270
#check Erdos128.slice9_291_293
#print axioms Erdos128.slice9_265_270
#print axioms Erdos128.slice9_291_293

section
open Erdos128.Cert9

set_option maxHeartbeats 1000000000
set_option maxRecDepth 32000

/- Both controls use the actual first dictionary entry. Incrementing
the stored sum by one must fail even on a highly symmetric host. -/
example : slotOK rt7 family265_7 dict7 (fun i => m265_7 i + 1) 0 = false := by
  decide +kernel

example : slotOK rt5 family291_5 dict5 (fun i => m291_5 i + 1) 0 = false := by
  decide +kernel

end

/- Audit all constants by defining module, including generated helpers,
private declarations, data and declarations outside both proof closures. -/
open Lean in
run_cmd do
  let hdr := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  let mut pilot : Nat := 0
  for mod in hdr.moduleNames, data in hdr.moduleData do
    if Name.isPrefixOf `Erdos128 mod then
      modules := modules + 1
      for decl in data.constants do
        for dep in ← collectAxioms decl.name do
          unless allowed.contains dep do
            throwError "{mod} declaration {decl.name} depends on {dep}"
        decls := decls + 1
        if decl.name == `Erdos128.slice9_265_270 || decl.name == `Erdos128.slice9_291_293 then
          pilot := pilot + 1
        if let .thmInfo _ := decl then proofs := proofs + 1
  if pilot < 2 then throwError "Missing pilot declarations"
  logInfo m!"Checked {decls} declarations including {proofs} proofs across {modules} Erdos128 modules. Found both pilot theorems."
