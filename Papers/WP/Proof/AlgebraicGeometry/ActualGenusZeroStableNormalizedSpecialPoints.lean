import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNormalizedComponentSpecialPointBound
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPushout

/-! A genuine genus-zero normalized component of the original stable
marked curve has at least three actual special points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

private abbrev inclusion := actualReducedCurveComponentι (e j)
private abbrev normalized :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))

set_option maxHeartbeats 1800000 in
-- Apply classification and conductor descent to the same original component.
/-- Every actual genus-zero normalized component of a stable marked
nodal field curve has three pairwise distinct actual special points.
The count includes both genuine original branches of self-nodes. -/
theorem actualGenusZeroStableNormalizedComponent_exists_three_specialPoints
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (sOver : ∀ k, s k ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)]
    (hZero : Subsingleton (nativeStructureCohomology (normalized e j ≫ inclusion e j ≫ q) 1)) :
    ∃ p r t : Spec (CommRingCat.of K) ⟶ N e j,
      p ∈ originalNormalizedSpecialPoints q e s j ∧
      r ∈ originalNormalizedSpecialPoints q e s j ∧
      t ∈ originalNormalizedSpecialPoints q e s j ∧ p ≠ r ∧ p ≠ t ∧ r ≠ t := by
  let i := inclusion e j
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, range_subschemeι]
    rfl
  have hI : Set.range i ∈ irreducibleComponents X := hi.symm ▸ (e j).property
  obtain ⟨E, hE⟩ := exists_actualGenusZeroNodalClosedComponentNormalization_projectiveLineIso
    q hNodal i hI hZero
  let a := Sigma.ι (N e) j
  let f := actualReducedCurveComponentNormalizationMap e
  have ha : a ≫ f = normalized e j ≫ i := Sigma.ι_comp_desc _ _
  have hOver : E.inv ≫ a ≫ f ≫ q = lineStructureMorphism K := by
    rw [← Category.assoc a f, ha, Category.assoc (normalized e j), ← hE, E.inv_hom_id_assoc]
  exact originalNormalizedSpecialPoints_exists_three_of_conductorPushout q e s j
    hNodal hDim (actualNodalNormalizedConductor_isPushout q hNodal e) sOver E.symm hOver

end WP.AlgebraicGeometry.MarkedCurves
