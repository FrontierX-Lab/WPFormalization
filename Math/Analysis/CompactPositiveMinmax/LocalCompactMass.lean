import Vendor.EllipticPdes.Analysis.FrechetKolmogorov

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set

namespace WP.Analysis.CompactMinmax

/-- A family of real smooth chart functions with a common compact support
and common mass and derivative bounds has precompact mass. -/
theorem totallyBounded_of_smooth_chart_energy {n : ℕ} (S : Set (EucL2 n)) {R M Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hMass : ∀ u ∈ S, ‖u‖ ≤ M)
    (hChart : ∀ u ∈ S, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 f ∧ tsupport f ⊆ closedBall 0 R ∧
      f =ᵐ[volume] (u : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      (∫ z, ‖fderiv ℝ f z‖ ^ 2) ≤ Λ ^ 2) : TotallyBounded S := by
  apply totallyBounded_of_lipschitz_translation S (R := R) (Λ := Λ) hMass
  · intro u hu
    obtain ⟨f, _, hSupp, hEq, _⟩ := hChart u hu
    filter_upwards [hEq] with z hAE hz
    rw [← hAE]
    exact image_eq_zero_of_notMem_tsupport (fun h => hz (hSupp h))
  · intro u hu h
    obtain ⟨f, hSmooth, hSupp, hEq, hE⟩ := hChart u hu
    have hc : HasCompactSupport f :=
      (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hSupp
    have hTrans : (fun z => f (z + h)) =ᵐ[volume]
        (fun z => (u : EuclideanSpace ℝ (Fin n) → ℝ) (z + h)) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hEq
    have hSq : ‖transL2 h u - u‖ ^ 2 = ∫ z, (f (z + h) - f z) ^ 2 := by
      rw [norm_sq_transL2_sub]
      apply integral_congr_ae
      filter_upwards [hEq, hTrans] with z hz hz'
      rw [hz, hz']
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hΛ (norm_nonneg _))).mp
    rw [hSq, mul_pow, mul_comm (Λ ^ 2)]
    exact (integral_sq_sub_translation_le hSmooth hc h).trans
      (mul_le_mul_of_nonneg_left hE (sq_nonneg _))

end WP.Analysis.CompactMinmax
