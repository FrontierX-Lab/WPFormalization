import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorGenusFormula
import Mathlib.Algebra.BigOperators.Fin

/-! The first original structure cohomology is preserved when a rational bridge
is replaced by one node, as read from the two actual normalized nodal curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
  [ConnectedSpace ↥X] [ConnectedSpace ↥Y]
  (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
  [IsProper p] [IsProper q] {n : ℕ}
  (e : Fin (n + 1 + 1) ≃ IrreducibleComponent X) (e' : Fin (n + 1) ≃ IrreducibleComponent Y)
  (j : Fin (n + 1 + 1))

private abbrev NX (i : Fin (n + 1 + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))
private abbrev NY (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e' i))

set_option maxHeartbeats 2500000 in
-- Apply the original conductor formula on both curves and account for the original bridge.
/-- Removing the chosen genus-zero component and replacing its two original nodes by one
preserves native arithmetic genus when the retained normalized schemes agree over the field. -/
theorem actualNodalRationalBridge_nativeGenus_eq
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q)
    (hPX : topologicalKrullDim X ≤ 1) (hQY : topologicalKrullDim Y ≤ 1)
    (hZero : Module.finrank K
      (nativeStructureCohomology (actualNormalizedComponentGround p e j) 1) = 0)
    (E : ∀ i, NX e (j.succAbove i) ≅ NY e' i)
    (hE : ∀ i, (E i).hom ≫ actualNormalizedComponentGround q e' i =
      actualNormalizedComponentGround p e (j.succAbove i))
    (hNodes : Nat.card ↥(actualNodalSingularScheme p) =
      Nat.card ↥(actualNodalSingularScheme q) + 1) :
    Module.finrank K (nativeStructureCohomology p 1) =
      Module.finrank K (nativeStructureCohomology q 1) := by
  let G (i : Fin (n + 1 + 1)) :=
    Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround p e i) 1)
  let G' (i : Fin (n + 1)) :=
    Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q e' i) 1)
  have hRetained (i : Fin (n + 1)) : G (j.succAbove i) = G' i :=
    (nativeStructureCohomologyIso (actualNormalizedComponentGround p e (j.succAbove i))
      (actualNormalizedComponentGround q e' i) (E i) (hE i) 1).finrank_eq.symm
  have hSum : ∑ i, G i = ∑ i, G' i := by
    rw [Fin.sum_univ_succAbove G j, show G j = 0 from hZero, zero_add]
    exact Finset.sum_congr rfl fun i _ => hRetained i
  have hp := actualNodalConductor_nativeGenusFormula p e hP hPX
  have hq := actualNodalConductor_nativeGenusFormula q e' hQ hQY
  change Module.finrank K (nativeStructureCohomology p 1) + (n + 1 + 1) =
    (∑ i, G i) + Nat.card ↥(actualNodalSingularScheme p) + 1 at hp
  change Module.finrank K (nativeStructureCohomology q 1) + (n + 1) =
    (∑ i, G' i) + Nat.card ↥(actualNodalSingularScheme q) + 1 at hq
  rw [hSum, hNodes] at hp
  omega

end WP.AlgebraicGeometry.MarkedCurves
