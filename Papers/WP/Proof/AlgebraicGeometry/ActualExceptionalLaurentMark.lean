import Papers.WP.Proof.AlgebraicGeometry.ActualStandardNodeMarkedGeometry

/-! A rational point of the actual Laurent overlap has its genuine nonzero exceptional coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A field-valued mark in the actual Laurent overlap of a zero node is an
actual nonzero finite marked point of that same exceptional projective line. -/
theorem actualExceptionalLaurentMark_nonzero_coordinate (K : Type) [Field K]
    (s : Spec (CommRingCat.of K) ⟶ expandedCurve (0 : K) 0)
    (hs : s ≫ expandedProjection (0 : K) 0 = 𝟙 _)
    (h : s (IsLocalRing.closedPoint K) ∈ Set.range (expandedMarkChart (0 : K) 0)) :
    ∃ r : K, r ≠ 0 ∧ s = affinePoint K r ≫ exceptionalInclusion K := by
  let j := expandedMarkChart (0 : K) 0
  have hRange : Set.range s ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint K)]
  let l := IsOpenImmersion.lift j s hRange
  have hl : l ≫ j = s := IsOpenImmersion.lift_fac _ _ _
  have hlK : l ≫ Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) = 𝟙 _ := by
    rw [← expandedMarkChart_toCoefficientBase, ← Category.assoc, hl, hs]
  let a := Spec.preimage l
  have ha : a.hom.comp (algebraMap K (LaurentPolynomial K)) = RingHom.id K := by
    apply RingHom.ext
    intro x
    have hMap : Spec.map (CommRingCat.ofHom (a.hom.comp (algebraMap K (LaurentPolynomial K)))) =
        Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage, hlK]
      exact (Spec.map_id _).symm
    exact congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of K => g.hom x) (Spec.map_injective hMap)
  let e : LaurentPolynomial K →ₐ[K] K := {
    a.hom with
    commutes' := RingHom.congr_fun ha }
  let r := e (LaurentPolynomial.T (-1))
  have hr : r ≠ 0 := ((LaurentPolynomial.isUnit_T (-1)).map e).ne_zero
  refine ⟨r, hr, ?_⟩
  have he : e.toRingHom.comp (NonzeroProjectiveLine.lineLaurentPolynomial K false) =
      (Polynomial.aeval r : Polynomial K →ₐ[K] K).toRingHom := by
    change (e.comp (Polynomial.aeval (LaurentPolynomial.T (-1)) : Polynomial K →ₐ[K] LaurentPolynomial K)).toRingHom = _
    apply congrArg AlgHom.toRingHom
    exact Polynomial.algHom_ext (by simp [r])
  rw [← hl, show j = _ from expandedZeroMarkChart_through_exceptionalLine K, ← Category.assoc l, ← Spec.map_preimage l,
    ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (e.toRingHom.comp (NonzeroProjectiveLine.lineLaurentPolynomial K false))) ≫
    NonzeroProjectiveLine.linePolynomialChart K false ≫ exceptionalInclusion K = _
  rw [he]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
