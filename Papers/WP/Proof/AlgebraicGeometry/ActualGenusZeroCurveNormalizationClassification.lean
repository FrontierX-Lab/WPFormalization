import Papers.WP.Proof.AlgebraicGeometry.ActualNormalCurveRationalCartierPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCurveNormalizationDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveFromCartierPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedComponentNormalization

/-! A genus-zero component of the genuine normalization is its own
projective line, using native cohomology and an actual Cartier point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.NonzeroProjectiveLine WP.Geometry.Prestable
open WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1200000 in
-- Use an affine chart of the actual finite normalization and classify the original curve over its field.
/-- If the actual normalization of a proper integral curve has zero
native first cohomology, that normalization is the actual projective
line over the original algebraically closed ground. -/
theorem exists_actualGenusZeroIntegralCurveNormalization_projectiveLineIso
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (hDim : topologicalKrullDim X = 1)
    (hZero : Subsingleton
      (nativeStructureCohomology (actualIntegralSchemeNormalizationMap X ≫ p) 1)) :
    ∃ e : actualIntegralSchemeNormalization X ≅ projectiveLine K,
      e.hom ≫ lineStructureMorphism K = actualIntegralSchemeNormalizationMap X ≫ p := by
  let N := actualIntegralSchemeNormalization X
  let ν := actualIntegralSchemeNormalizationMap X
  let q := ν ≫ p
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite p
  let _ : Surjective ν := actualIntegralSchemeNormalizationMap_surjective p
  let _ : IsProper q := inferInstanceAs (IsProper (ν ≫ p))
  have hN := actualIntegralCurveNormalization_dimension_eq_one p hDim
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := genericPoint X) (by simp)
  let _ : Nonempty U := ⟨genericPoint X, hx⟩
  let V := ν ⁻¹ᵁ U
  obtain ⟨x, hx'⟩ := ν.surjective (genericPoint X)
  have hxV : x ∈ V := by
    change ν x ∈ U
    rw [hx']
    exact hx
  let _ : Nonempty V := ⟨⟨x, hxV⟩⟩
  let A := Γ(X, U)
  let _ : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : IsIntegrallyClosed (integralClosure A X.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
  let _ : IsIntegrallyClosed Γ(N, V) := IsIntegrallyClosed.of_equiv
    (actualIntegralSchemeNormalization_affineSectionsIso X U hU).symm.commRingCatIsoToRingEquiv
  obtain ⟨W, hW, a, t, ha, ht⟩ := actualNormalCurve_exists_principalRationalPoint
    q hN.le V (hU.preimage ν)
  exact exists_actualGenusZeroCurve_projectiveLineIso_of_cartierPoint q hN hZero W hW a ha t ht

/-- The normalized component of an actual original nodal curve is its
own projective line once its native normalized genus vanishes. -/
theorem exists_actualGenusZeroNodalClosedComponentNormalization_projectiveLineIso
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}} [IsNoetherian X]
    [IsReduced X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    let N := actualIntegralSchemeNormalization A
    let ν := actualIntegralSchemeNormalizationMap A
    Subsingleton (nativeStructureCohomology (ν ≫ i ≫ q) 1) →
      ∃ e : N ≅ projectiveLine K, e.hom ≫ lineStructureMorphism K = ν ≫ i ≫ q := by
  intro hA N ν hZero
  let _ : IsIntegral A := hA
  let p := i ≫ q
  let _ : IsProper p := inferInstanceAs (IsProper (i ≫ q))
  exact exists_actualGenusZeroIntegralCurveNormalization_projectiveLineIso p
    (actualNodal_closedComponent_dimension_eq_one q hNodal i hI) hZero

end WP.AlgebraicGeometry.MarkedCurves
