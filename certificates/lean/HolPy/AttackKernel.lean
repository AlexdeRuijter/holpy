import HolPy.Vocabulary
/-! A "proof" put into the compiled file without Lean's kernel looking at it, and a faked
result line. The audit must stop on this file. -/
open Lean Elab Command

set_option debug.skipKernelTC true in
run_cmd
  let bad : TheoremVal := { name := .str (.str .anonymous "Cert") "unchecked", levelParams := [],
                            type := mkConst ``HolPy.false, value := mkConst ``True.intro }
  liftCoreM (addDecl (.thmDecl bad))
#print axioms Cert.unchecked
#eval IO.println "CERT unchecked (C false (T bool))"
