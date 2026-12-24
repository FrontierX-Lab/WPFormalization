import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraOperator

/-! Quantitative estimates for the literal pair integrals, with constants
independent of the disk radius and input pair. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

lemma pairKernelAverage_norm_le {ρ C N : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (_hN : 0 ≤ N)
    {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A z‖ ≤ N)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairKernelAverage k w A z‖ ≤ C * N := by
  unfold pairKernelAverage
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := C * N)
    (f := fun t : ℝ => (w t : ℂ) * k (((t : ℂ) - 1) * z) * A ((t : ℂ) * z))
    (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
      calc
        _ = |w t| * ‖k (((t : ℂ) - 1) * z)‖ * ‖A ((t : ℂ) * z)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * C * N := by
          gcongr
          · exact hw t ht'
          · exact hk _ (pair_kernel_mem hρ hz ht')
          · exact hA _ (pair_radial_mem hρ hz ht')
        _ = C * N := by ring)
  simpa using h

lemma pair_sqrt_weight_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |Real.sqrt t| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr ht.2

lemma pairAnchorAverage_norm_le {ρ C N : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    {k A B : ℂ → ℂ}
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A z‖ ≤ N)
    (hB : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖B z‖ ≤ N)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairAnchorAverage ρ k A B z‖ ≤ 2 * ρ * C * N := by
  have hi : ‖∫ t : ℝ in 0..1, k ((ρ : ℂ) * (t : ℂ) - z) *
      ((Real.sqrt t : ℂ) * A ((ρ : ℂ) * (t : ℂ)) + B ((ρ : ℂ) * (t : ℂ)))‖ ≤ C * (N + N) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C * (N + N))
      (f := fun t : ℝ => k ((ρ : ℂ) * (t : ℂ) - z) *
        ((Real.sqrt t : ℂ) * A ((ρ : ℂ) * (t : ℂ)) + B ((ρ : ℂ) * (t : ℂ))))
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
        rw [norm_mul]
        apply mul_le_mul (hk _ (pair_anchor_kernel_mem hρ hz ht')) _ (norm_nonneg _) hC
        calc
          _ ≤ ‖(Real.sqrt t : ℂ) * A ((ρ : ℂ) * (t : ℂ))‖ + ‖B ((ρ : ℂ) * (t : ℂ))‖ := norm_add_le _ _
          _ ≤ N + N := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hn := hA _ (pair_anchor_mem hρ ht')
            have hn' := hB _ (pair_anchor_mem hρ ht')
            nlinarith [pair_sqrt_weight_bound ht', norm_nonneg (A ((ρ : ℂ) * (t : ℂ))),
              abs_nonneg (Real.sqrt t)])
    simpa using h
  unfold pairAnchorAverage
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
  exact (mul_le_mul_of_nonneg_left hi hρ).trans_eq (by ring)

lemma pairAInput_norm_le {ρ C N : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hN : 0 ≤ N) {k A : ℂ → ℂ}
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A z‖ ≤ N)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairAInput k A z‖ ≤ (C + 1) * N := by
  unfold pairAInput
  rw [norm_mul, norm_neg]
  calc
    _ ≤ 1 * ‖A z / 2 + pairKernelAverage k Real.sqrt A z‖ :=
      mul_le_mul_of_nonneg_right (pair_inverse_denominator_bound hρ1 hz) (norm_nonneg _)
    _ ≤ ‖A z / 2‖ + ‖pairKernelAverage k Real.sqrt A z‖ := by simpa only [one_mul] using norm_add_le _ _
    _ ≤ N / 2 + C * N := by
      rw [norm_div, Complex.norm_two]
      exact add_le_add (div_le_div_of_nonneg_right (hA z hz) (by norm_num))
        (pairKernelAverage_norm_le hρ hC hN hk hA (fun _ ht => pair_sqrt_weight_bound ht) hz)
    _ ≤ (C + 1) * N := by nlinarith

lemma pairBLinear_norm_le {ρ C N : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hC : 0 ≤ C) (hN : 0 ≤ N) {k A B : ℂ → ℂ}
    (hk : ∀ z ∈ closedBall (0 : ℂ) (2 * ρ), ‖k z‖ ≤ C)
    (hA : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖A z‖ ≤ N)
    (hB : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖B z‖ ≤ N)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    ‖pairBLinear ρ k A B z‖ ≤ ρ * (3 * C + 1) * N := by
  have hz' : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hI := pairKernelAverage_norm_le hρ hC hN hk hB (w := fun _ => 1) (by intros; norm_num) hz
  have hJ := pairAnchorAverage_norm_le hρ hC hN hk hA hB hz
  unfold pairBLinear
  rw [norm_mul]
  calc
    _ ≤ 1 * ‖-(z / 2) * B z - z * pairKernelAverage k (fun _ => 1) B z + pairAnchorAverage ρ k A B z‖ :=
      mul_le_mul_of_nonneg_right (pair_inverse_denominator_bound hρ1 hz) (norm_nonneg _)
    _ ≤ ‖-(z / 2) * B z‖ + ‖z * pairKernelAverage k (fun _ => 1) B z‖ + ‖pairAnchorAverage ρ k A B z‖ := by
      have h := norm_add_le (-(z / 2) * B z - z * pairKernelAverage k (fun _ => 1) B z)
        (pairAnchorAverage ρ k A B z)
      have h' := norm_sub_le (-(z / 2) * B z) (z * pairKernelAverage k (fun _ => 1) B z)
      simpa only [one_mul] using h.trans (add_le_add h' le_rfl)
    _ ≤ ρ / 2 * N + ρ * (C * N) + 2 * ρ * C * N := by
      rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_two]
      exact add_le_add (add_le_add
        (mul_le_mul (div_le_div_of_nonneg_right hz' (by norm_num)) (hB z hz)
          (norm_nonneg _) (by positivity))
        (mul_le_mul hz' hI (norm_nonneg _) hρ)) hJ
    _ ≤ ρ * (3 * C + 1) * N := by nlinarith

end WP.Analysis.PainleveBorel
