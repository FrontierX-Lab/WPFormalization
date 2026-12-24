import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameDifferentialIdeal

/-! No poles for the logarithmic derivative at a Gauss valuation, with the
original canonical frame and the equation of a smooth section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves

open IsLocalRing

variable {R A B L : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
  [IsDomain B] [ValuationRing B] [Algebra R B] [Field L] [Algebra B L] [IsFractionRing B L]
  (C : ActualRelativeAffineCanonicalLine R A) (e : A ≃ₗ[A] C.coefficientModule)

private abbrev δ := actualCanonicalFrameDerivative C e

omit [Algebra R B] in
/-- A Cartier parameter cutting out a section in a smooth curve chart has
invertible derivative at every valuation centered on the section. -/
theorem actualSmoothSection_frameDerivative_unit (φ : A →+* B) (t : A)
    (ht : ¬ IsUnit (φ t)) (hs : Smooth (Spec.algebraMap R A))
    (hsec : ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ Ideal.span {t}) :
    IsUnit (φ (δ C e t)) := by
  by_contra hu
  have hm : actualDifferentialIdeal (δ C e) ≤ Ideal.comap φ (maximalIdeal B) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨r,hr⟩ := hsec a
    obtain ⟨u,hu'⟩ := Ideal.mem_span_singleton.mp hr
    have he : a = t * u + algebraMap R A r := sub_eq_iff_eq_add.mp hu'
    change φ (δ C e a) ∈ maximalIdeal B
    rw [he, map_add, Derivation.map_algebraMap, add_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ht) (Ideal.mul_mem_left _ _ hu)
  rw [actualCanonicalFrameDerivative_ideal_smooth C e hs] at hm
  have h : φ 1 ∈ maximalIdeal B := hm (show (1 : A) ∈ (⊤ : Ideal A) from trivial)
  exact h (isUnit_one.map φ)

variable [Algebra.EssFiniteType R A] (φ : A →+* B) (γ : Derivation R B B)

set_option maxHeartbeats 1300000 in
-- At a marked centre divide by the local Cartier equation; elsewhere invert the marking unit.
/-- The pullback coefficient in the actual canonical logarithmic frame lies in
the valuation ring, whether the centre is smooth, marked, or a node. -/
theorem actualValuedCanonicalFrame_logarithmic_integer
    (hg : ∀ b : B, b ∣ γ b) (hne : ∃ a, γ (φ a) ≠ 0)
    (t : A) (ht : algebraMap B L (φ t) ≠ 0)
    (hchart : IsUnit (φ t) ∨ Smooth (Spec.algebraMap R A) ∧
      ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ Ideal.span {t})
    (z : L) (hz : ∀ a, algebraMap B L (γ (φ a)) =
      z * algebraMap B L (φ (t * δ C e a))) :
    z ∈ Set.range (algebraMap B L) := by
  by_cases hunit : IsUnit (φ t)
  · have he (a : A) : algebraMap B L (γ (φ a)) =
        z * algebraMap B L (φ t) * algebraMap B L (φ (δ C e a)) := by
      rw [hz, map_mul, map_mul, mul_assoc]
    obtain ⟨w,hw⟩ := actualValuedDifferential_comparison_integer (δ C e) γ φ
      (actualCanonicalFrameDerivative_ideal C e) hg hne _ he
    obtain ⟨u,hu⟩ := hunit.exists_right_inv
    exact ⟨w * u, by rw [map_mul,hw,mul_assoc,← map_mul,hu,map_one,mul_one]⟩
  · obtain ⟨hs,hsec⟩ := hchart.resolve_left hunit
    have hu := actualSmoothSection_frameDerivative_unit C e φ t hunit hs hsec
    obtain ⟨w,hw⟩ := hg (φ t)
    obtain ⟨u,hu'⟩ := hu.exists_right_inv
    have he := hz t
    rw [hw,map_mul,map_mul φ,map_mul,mul_left_comm z] at he
    have eq := mul_left_cancel₀ ht he
    exact ⟨w * u, by rw [map_mul,eq,mul_assoc,← map_mul,hu',map_one,mul_one]⟩

end WP.AlgebraicGeometry.MarkedCurves
