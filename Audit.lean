module
-- Module-system port for Palomar. Original source credits are in NOTICE.

import Lean
import all AffineWeights
import all Conjectures.ArxivProblems.GeneralizedPaleyStability
import all Conjectures.ArxivProblems.PaleyCliqueGap
import all Conjectures.ArxivProblems.PaleyCliqueGap.Caps
import all Conjectures.ArxivProblems.PaleyCliqueGap.Charts
import all Conjectures.ArxivProblems.PaleyCliqueGap.ComponentRates
import all Conjectures.ArxivProblems.PaleyCliqueGap.CompositePower
import all Conjectures.ArxivProblems.PaleyCliqueGap.Correspondence
import all Conjectures.ArxivProblems.PaleyCliqueGap.Cube125
import all Conjectures.ArxivProblems.PaleyCliqueGap.CubicCosts
import all Conjectures.ArxivProblems.PaleyCliqueGap.CubicGraphs
import all Conjectures.ArxivProblems.PaleyCliqueGap.CubicInputs
import all Conjectures.ArxivProblems.PaleyCliqueGap.Cyclic
import all Conjectures.ArxivProblems.PaleyCliqueGap.Density
import all Conjectures.ArxivProblems.PaleyCliqueGap.DigitPairs
import all Conjectures.ArxivProblems.PaleyCliqueGap.DigitShifts
import all Conjectures.ArxivProblems.PaleyCliqueGap.EarlyRanks
import all Conjectures.ArxivProblems.PaleyCliqueGap.EndCube
import all Conjectures.ArxivProblems.PaleyCliqueGap.EndSquare
import all Conjectures.ArxivProblems.PaleyCliqueGap.Equality
import all Conjectures.ArxivProblems.PaleyCliqueGap.Intersections
import all Conjectures.ArxivProblems.PaleyCliqueGap.Kernels
import all Conjectures.ArxivProblems.PaleyCliqueGap.Marked
import all Conjectures.ArxivProblems.PaleyCliqueGap.Norm
import all Conjectures.ArxivProblems.PaleyCliqueGap.Pencil
import all Conjectures.ArxivProblems.PaleyCliqueGap.Prime
import all Conjectures.ArxivProblems.PaleyCliqueGap.Quartic
import all Conjectures.ArxivProblems.PaleyCliqueGap.Reduction
import all Conjectures.ArxivProblems.PaleyCliqueGap.RowSpaces
import all Conjectures.ArxivProblems.PaleyCliqueGap.Rows
import all Conjectures.ArxivProblems.PaleyCliqueGap.SignedCurve
import all Conjectures.ArxivProblems.PaleyCliqueGap.Small
import all Conjectures.ArxivProblems.PaleyCliqueGap.Specialization
import all Conjectures.ArxivProblems.PaleyCliqueGap.SquareGraphs
import all Conjectures.ArxivProblems.PaleyCliqueGap.SquarePower
import all Conjectures.ArxivProblems.PaleyCliqueGap.SquareRank
import all Conjectures.ArxivProblems.PaleyCliqueGap.Window
import all Conjectures.ArxivProblems.PaleyDensitySpectrum
import all Conjectures.ArxivProblems.PaleyJointWeights
import all Conjectures.ArxivProblems.PaleyJointWeights.Components
import all Conjectures.ArxivProblems.PaleyJointWeights.Counting
import all Conjectures.ArxivProblems.PaleyJointWeights.Lifting
import all Conjectures.ArxivProblems.PaleyJointWeights.Patterns
import all Conjectures.ArxivProblems.PaleyJointWeights.Projective
import all Conjectures.ArxivProblems.PaleySupportGap
import all Conjectures.ArxivProblems.PowerCliqueSpectrum
import all Conjectures.ArxivProblems.PowerCliqueSpectrum.Geometry
import all Conjectures.ArxivProblems.PowerCliqueSpectrum.Interpolation
import all Conjectures.ArxivProblems.PowerCliqueSpectrum.Rigidity
import all Conjectures.ArxivProblems.PowerCliqueSpectrum.Torus
import all Conjectures.ArxivProblems.PowerDifferenceRigidity
import all QuadraticLimits
import all SecondSupport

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
