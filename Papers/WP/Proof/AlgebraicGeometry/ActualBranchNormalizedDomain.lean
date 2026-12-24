import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRationalCrossing

/-! The actual normalization in a reduced Noetherian total quotient ring has domain stalks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial
open scoped nonZeroDivisors

variable {A B Q : Type} [CommRing A] [CommRing B] [CommRing Q]

theorem idempotent_split [IsArtinianRing Q] [_root_.IsReduced Q]
    (x y : Q) (h : x * y = 0) :
    ∃ e : Q, e * e = e ∧ (1 - e) * x = 0 ∧ e * y = 0 := by
  classical
  let f := IsArtinianRing.equivPi Q
  let z (m : MaximalSpectrum Q) : Q ⧸ m.asIdeal := if f x m = 0 then 0 else 1
  have he : f (f.symm z) = z := f.apply_symm_apply _
  refine ⟨f.symm z, f.injective ?_, f.injective ?_, f.injective ?_⟩
  · rw [map_mul, he]
    ext m
    simp only [Pi.mul_apply, z]
    split <;> simp
  · rw [map_mul, map_sub, map_one, map_zero, he]
    ext m
    by_cases hh : f x m = 0 <;> simp [z, hh]
  · rw [map_mul, map_zero, he]
    ext m
    have hz : f x m * f y m = 0 := by
      change (f x * f y) m = 0
      rw [← map_mul, h, map_zero]
      rfl
    rcases mul_eq_zero.mp hz with hu | hu <;> simp [z, hu]

theorem normalization_split (A Q : Type) [CommRing A] [CommRing Q] [Nontrivial A]
    [IsArtinianRing Q] [_root_.IsReduced Q] [Algebra A Q] [Algebra B Q]
    [IsIntegralClosure B A Q] (x y : B) (h : x * y = 0) :
    ∃ e : B, (1 - e) * x = 0 ∧ e * y = 0 := by
  let f := algebraMap B Q
  have hf := IsIntegralClosure.algebraMap_injective B A Q
  obtain ⟨e, he, hx, hy⟩ := idempotent_split (f x) (f y) (by rw [← map_mul, h, map_zero])
  have hi : _root_.IsIntegral A e := by
    refine ⟨X ^ 2 - X, monic_X_pow_sub (by rw [degree_X]; norm_num), ?_⟩
    simp [sq, he]
  obtain ⟨t, ht⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hi
  change f t = e at ht
  refine ⟨t, hf ?_, hf ?_⟩
  · change f ((1 - t) * x) = f 0
    rw [map_mul, map_sub, ht, map_one, map_zero, hx]
  · change f (t * y) = f 0
    rw [map_mul, ht, map_zero, hy]

theorem normalization_domain (A : Type) [CommRing A] [IsNoetherianRing A] [_root_.IsReduced A]
    [Nontrivial A] [Algebra B (FractionRing A)] [IsIntegralClosure B A (FractionRing A)]
    (P : Ideal B) [P.IsPrime] : IsDomain (Localization.AtPrime P) := by
  have : IsArtinianRing (FractionRing A) := actualReducedNoetherian_totalQuotient_isArtinian A _
  have : _root_.IsReduced (FractionRing A) := isReduced_localizationPreserves A⁰ _ inferInstance
  have : NoZeroDivisors (Localization.AtPrime P) := by
    constructor
    intro x y he
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    obtain ⟨⟨c, d⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    change IsLocalization.mk' _ a b * IsLocalization.mk' _ c d = 0 at he
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at he
    obtain ⟨s, hs⟩ := he
    obtain ⟨e, ha, hc⟩ := normalization_split A (FractionRing A) (↑s * a) c
      ((mul_assoc _ _ _).trans hs)
    by_cases hh : e ∈ P
    · left
      have ht : 1 - e ∈ P.primeCompl := fun ht =>
        (Ideal.ne_top_iff_one _ |>.mp (Ideal.IsPrime.ne_top inferInstance))
          (by simpa using P.add_mem ht hh)
      exact (IsLocalization.mk'_eq_zero_iff _ _).mpr
        ⟨⟨1 - e, ht⟩ * s, (mul_assoc _ _ _).trans ha⟩
    · right
      exact (IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨⟨e, hh⟩, hc⟩
  exact NoZeroDivisors.to_isDomain _

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
