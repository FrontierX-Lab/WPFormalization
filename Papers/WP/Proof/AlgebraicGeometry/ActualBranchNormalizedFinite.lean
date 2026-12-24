import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizationProduct

/-! Finiteness of the full normalization over a characteristic-zero Dedekind base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors TensorProduct
open TensorProduct Polynomial

variable {R B C Q : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing Q]
    [Algebra R B] [Algebra B C] [Algebra B Q] [Algebra C Q] [IsScalarTower B C Q]
    [Algebra R C] [Algebra R Q] [IsScalarTower R B C] [IsScalarTower R B Q]
    [IsScalarTower R C Q] [Module.Finite R B] [IsIntegralClosure C B Q]

include B in
theorem closure_over_base : IsIntegralClosure C R Q := by
  have : Algebra.IsIntegral B C := IsIntegralClosure.isIntegral_algebra B Q
  have : Algebra.IsIntegral R C := Algebra.IsIntegral.trans B
  refine ⟨IsIntegralClosure.algebraMap_injective C B Q, fun {x} => ⟨?_, ?_⟩⟩
  · intro hx
    exact (IsIntegralClosure.isIntegral_iff (A := C) (R := B)).mp hx.tower_top
  · rintro ⟨y, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := R) y).algebraMap

variable [IsDedekindDomain R] [CharZero R] [IsFractionRing B Q] [Module.Flat R B]
    [_root_.IsReduced B]

include B in
theorem line_decomposition :
    (∀ p : MaximalSpectrum Q, let P := integralClosure R (Q ⧸ p.asIdeal)
      Module.Finite R P ∧ IsDedekindDomain P ∧ Function.Injective (algebraMap R P)) ∧
    Finite (MaximalSpectrum Q) ∧
    Nonempty (C ≃ₐ[R] ∀ p : MaximalSpectrum Q, integralClosure R (Q ⧸ p.asIdeal)) := by
  obtain ⟨f, hf, hF⟩ := finite_fraction_action (R := R) (B := B) (Q := Q)
  have : IsArtinianRing Q := IsArtinianRing.of_finite (FractionRing R) Q
  have : _root_.IsReduced Q := isReduced_localizationPreserves B⁰ _ inferInstance
  have : IsIntegralClosure C R Q := closure_over_base (B := B)
  have : ∀ p : MaximalSpectrum Q, Module.Finite R (integralClosure R (Q ⧸ p.asIdeal)) :=
    fun p => (normalized_field_factor (R := R) p).1
  exact ⟨normalized_field_factor, inferInstance, normalization_product⟩

include B Q in
theorem line_normalized_finite : Module.Finite R C := by
  obtain ⟨hs, hf, ⟨e⟩⟩ := line_decomposition (R := R) (B := B) (C := C) (Q := Q)
  have : ∀ p : MaximalSpectrum Q, Module.Finite R (integralClosure R (Q ⧸ p.asIdeal)) :=
    fun p => (hs p).1
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
