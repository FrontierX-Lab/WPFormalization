import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCurveNormalizationDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualProperIntegralCurveNativeH1Graph

/-! The original irreducible components of an actual geometric nodal
curve have their true finite normalizations, with proper structure and
finite native first cohomology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1200000 in
-- The reduction and normalization retain the exact original closed component morphism.
/-- The normalization of the given actual reduced closed component is a
proper normal integral curve, finite surjective over that component and
finite over the original geometric nodal curve. Its own native first
structure cohomology is finite-dimensional. -/
theorem actualNodalClosedComponent_normalization
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}} [IsNoetherian X]
    [IsReduced X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    let N := actualIntegralSchemeNormalization A
    let ν := actualIntegralSchemeNormalizationMap A
    let r := ν ≫ i ≫ q
    IsIntegral N ∧ IsFinite ν ∧ Surjective ν ∧ IsFinite (ν ≫ i) ∧ IsProper r ∧
      topologicalKrullDim N = 1 ∧
      (∀ x : N, IsIntegrallyClosed (N.presheaf.stalk x)) ∧
      Module.Finite K (nativeStructureCohomology r 1) := by
  intro hA N ν r
  let _ : IsIntegral A := hA
  let p := i ≫ q
  let _ : IsProper p := inferInstanceAs (IsProper (i ≫ q))
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite p
  let _ : IsProper r := inferInstanceAs (IsProper (ν ≫ p))
  have hDimA := actualNodal_closedComponent_dimension_eq_one q hNodal i hI
  have hDim : topologicalKrullDim N = 1 :=
    actualIntegralCurveNormalization_dimension_eq_one p hDimA
  exact ⟨inferInstance, inferInstance, actualIntegralSchemeNormalizationMap_surjective p,
    inferInstance, inferInstance, hDim,
    actualIntegralSchemeNormalization_stalk_isIntegrallyClosed A,
    actualProperIntegralCurve_nativeH1_finite r hDim⟩

end WP.AlgebraicGeometry.MarkedCurves
