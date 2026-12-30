import QuadraticLimits
import SecondSupport
import AffineWeights

/-!
Run with `lake env lean Audit.lean` after `lake build`.
Inspect the transitive axiom dependencies of all theorem declarations
(including private and generated ones) in the local library.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut mods : NameSet := {}
  for (n, ci) in env.constants do
    unless ci.isTheorem do continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`Conjectures.ArxivProblems).isPrefixOf m ||
        [`QuadraticLimits, `SecondSupport, `AffineWeights].contains m do continue
    mods := mods.insert m
    decls := decls.push n
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  for n in decls do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
      found := found.insert ax
  unless mods.toList.length == 53 do throwError "Unexpected module count: {mods.toList}"
  logInfo m!"Checked {decls.size} theorems in {mods.toList.length} modules. Axioms: {found.toList}"

#print axioms Conjectures.ArxivProblems.GeneralizedPaleyStability
#print axioms Conjectures.ArxivProblems.PowerCliqueSpectrum
#print axioms Conjectures.ArxivProblems.PaleySupportGap
#print axioms Conjectures.ArxivProblems.PaleyJointWeights
#print axioms PowerApplication.martin_yip_quadratic
#print axioms PaleyApplication.second_support
#print axioms JointApplication.affine_diagonal
