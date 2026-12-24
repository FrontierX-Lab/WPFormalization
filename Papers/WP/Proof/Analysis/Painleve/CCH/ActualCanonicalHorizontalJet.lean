import Papers.WP.Proof.Analysis.Painleve.CCH.NativeEntranceProfile

/-! An ordinary one-unit horizontal FTC estimate for the actual canonical
lower background. No boundary Cauchy disk or derivative decay is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveActualEntry
open Set Filter Complex MeasureTheory
open WP.External.PainleveAnalytic
open PainleveBorel PainleveSectorStable
open scoped Topology

lemma native_horizontal_derivative_identity (h : ℂ → ℂ) (z : ℂ)
    (ha : ∀ r ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ h (z + (r : ℂ)))
    (hz : ∀ r ∈ Icc (0 : ℝ) 1, z + (r : ℂ) ≠ 0)
    (he : ∀ r ∈ Icc (0 : ℝ) 1,
      deriv (deriv h) (z + (r : ℂ)) + deriv h (z + (r : ℂ)) / (z + (r : ℂ)) -
        h (z + (r : ℂ)) - h (z + (r : ℂ)) ^ 2 / 2 -
        (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4 = 0) :
    z * deriv h z = (z + 1) * h (z + 1) - z * h z -
      ∫ r : ℝ in (0 : ℝ)..1, h (z + (r : ℂ)) +
        (1 - (r : ℂ)) * (z + (r : ℂ)) *
          (h (z + (r : ℂ)) + h (z + (r : ℂ)) ^ 2 / 2 +
            (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4) := by
  let F : ℂ → ℂ := fun w =>
    (1 - w) * (z + w) * deriv h (z + w) + (z + w) * h (z + w)
  have hhc : ContinuousOn (fun r : ℝ => h (z + (r : ℂ))) (Icc 0 1) := by
    intro r hr
    exact ((ha r hr).differentiableAt.hasDerivAt.comp (r : ℂ)
      ((hasDerivAt_const (r : ℂ) z).add (hasDerivAt_id (r : ℂ)))).comp_ofReal.continuousAt
        |>.continuousWithinAt
  have hx : Continuous (fun r : ℝ => z + (r : ℂ)) := by fun_prop
  have hc : ContinuousOn (fun r : ℝ => h (z + (r : ℂ)) +
      (1 - (r : ℂ)) * (z + (r : ℂ)) *
        (h (z + (r : ℂ)) + h (z + (r : ℂ)) ^ 2 / 2 +
          (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4)) (Icc 0 1) :=
    hhc.add (((continuous_const.sub Complex.continuous_ofReal).mul hx).continuousOn.mul
      ((hhc.add ((hhc.pow 2).div_const 2)).add
        (continuousOn_const.div (hx.continuousOn.pow 4) (fun r hr => pow_ne_zero 4 (hz r hr)))))
  have hd (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun r : ℝ => F (r : ℂ))
        (h (z + (r : ℂ)) + (1 - (r : ℂ)) * (z + (r : ℂ)) *
          (h (z + (r : ℂ)) + h (z + (r : ℂ)) ^ 2 / 2 +
            (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4)) r := by
    have hr' : r ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hr
    have hp := (hasDerivAt_const (r : ℂ) z).add (hasDerivAt_id (r : ℂ))
    have h1 := (ha r hr').differentiableAt.hasDerivAt.comp (r : ℂ) hp
    have h2 := (ha r hr').deriv.differentiableAt.hasDerivAt.comp (r : ℂ) hp
    have he' : (z + (r : ℂ)) * deriv (deriv h) (z + (r : ℂ)) +
        deriv h (z + (r : ℂ)) = (z + (r : ℂ)) *
          (h (z + (r : ℂ)) + h (z + (r : ℂ)) ^ 2 / 2 +
            (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4) := by
      have hh := he r hr'
      field_simp [hz r hr'] at hh ⊢
      linear_combination hh
    have hf := (((((hasDerivAt_const (r : ℂ) (1 : ℂ)).sub
      (hasDerivAt_id (r : ℂ))).mul hp).mul h2).add (hp.mul h1)).comp_ofReal
    convert hf using 1
    · rfl
    · dsimp
      linear_combination -(1 - (r : ℂ)) * he'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc (by norm_num))
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, sub_self, zero_mul,
    add_zero, sub_zero, one_mul] at hi
  linear_combination hi

/-- The actual canonical lower background has an ordinary first derivative
bound at its negative imaginary boundary. It follows from a one-unit FTC,
not from a presumed analytic disk of uniform radius across that boundary. -/
theorem actual_lower_negative_ray_ordinary_jet :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧ ∀ t : ℝ, T ≤ t →
      ‖actualNativeSolution .lower (-(t : ℂ) * I)‖ ≤ C / t ^ 2 ∧
      ‖deriv (actualNativeSolution .lower) (-(t : ℂ) * I)‖ ≤ C / t ^ 2 := by
  obtain ⟨C, R, hC, hR, ha, hb⟩ := actualNativeSolution_closed_wedge .lower
  let B := C + C ^ 2 / 2 + 1
  refine ⟨4 * C + 2 * B, max R 2 + 1, by dsimp [B]; positivity,
    by linarith [le_max_right R 2], ?_⟩
  intro t ht
  have htR : R ≤ t := by linarith [le_max_left R 2]
  have ht1 : 1 ≤ t := by linarith [le_max_right R 2]
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
  have ht21 : 1 ≤ t ^ 2 := by nlinarith
  let z := -(t : ℂ) * I
  let h := actualNativeSolution .lower
  have hzn : ‖z‖ = t := by simp [z, abs_of_pos ht0]
  have hzQ : z ∈ stableWedge .lower R := by
    simpa only [PainleveActualTwoSector.ray_negative_imaginary] using
      selectedRay_mem_stableWedge .lower hR htR
  have hQ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : z + (r : ℂ) ∈ stableWedge .lower R :=
    stableWedge_horizontal hzQ hr.1
  have hn (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : t ≤ ‖z + (r : ℂ)‖ := by
    rw [← hzn]
    exact norm_le_horizontal_add hzQ.1 hr.1
  have hpow (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : t ^ 2 ≤ ‖z + (r : ℂ)‖ ^ 4 := by
    have hn1 : 1 ≤ ‖z + (r : ℂ)‖ := ht1.trans (hn r hr)
    have htn := pow_le_pow_left₀ ht0.le (hn r hr) 2
    have hn2 : 1 ≤ ‖z + (r : ℂ)‖ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (‖z + (r : ℂ)‖ ^ 2 - 1)]
  have hv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖h (z + (r : ℂ))‖ ≤ C / t ^ 2 := by
    have hh := hb _ (hQ r hr)
    norm_num [Real.rpow_eq_pow] at hh
    exact hh.trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ ht2 (hpow r hr)) hC.le)
  have hz (r : ℝ) (_hr : r ∈ Icc (0 : ℝ) 1) : z + (r : ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    have hi' : t = 0 := by simpa [z] using hi
    exact ht0.ne' hi'
  have hs (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (z + (r : ℂ)) / (PainleveNativeActual.action : ℂ) ∈ slitPlane := by
    right
    simp only [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, add_zero]
    apply div_ne_zero
    · simpa [z] using ht0.ne'
    · exact PainleveNativeActual.action_pos.ne'
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv (deriv h) (z + (r : ℂ)) + deriv h (z + (r : ℂ)) / (z + (r : ℂ)) -
        h (z + (r : ℂ)) - h (z + (r : ℂ)) ^ 2 / 2 -
        (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4 = 0 :=
    actualNativeSolution_ode .lower _ (hs r hr) (ha _ (hQ r hr))
  have hforce (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖h (z + (r : ℂ)) + h (z + (r : ℂ)) ^ 2 / 2 +
        (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4‖ ≤ B / t ^ 2 := by
    have hf : ‖(392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4‖ ≤ 1 / t ^ 2 := by
      rw [norm_div, norm_pow]
      norm_num
      calc
        _ ≤ (392 / 625 : ℝ) / t ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) ht2 (hpow r hr)
        _ ≤ _ := by simpa only [one_div] using
          div_le_div_of_nonneg_right (by norm_num : (392 / 625 : ℝ) ≤ 1) ht2.le
    have hsq : ‖h (z + (r : ℂ)) ^ 2 / (2 : ℂ)‖ ≤ (C ^ 2 / 2) / t ^ 2 := by
      rw [norm_div, norm_pow]
      norm_num
      calc
        _ ≤ (C / t ^ 2) ^ 2 / 2 := by gcongr; exact hv r hr
        _ ≤ (C ^ 2 / 2) / t ^ 2 := by
          field_simp
          nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr ht21)]
    apply ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hv r hr) hsq)) hf)).trans_eq
    dsimp [B]
    ring
  have hxy (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖z + (r : ℂ)‖ ≤ t + 1 := by
    calc
      _ ≤ ‖z‖ + ‖(r : ℂ)‖ := norm_add_le _ _
      _ ≤ t + 1 := by
        simpa only [hzn, Complex.norm_of_nonneg hr.1, add_comm] using add_le_add_left hr.2 t
  have hi := native_horizontal_derivative_identity h z (fun r hr => ha _ (hQ r hr)) hz he
  have hI : ‖∫ r : ℝ in (0 : ℝ)..1, h (z + (r : ℂ)) +
      (1 - (r : ℂ)) * (z + (r : ℂ)) *
        (h (z + (r : ℂ)) + h (z + (r : ℂ)) ^ 2 / 2 +
          (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4)‖ ≤
        C / t ^ 2 + (t + 1) * (B / t ^ 2) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun r : ℝ => h (z + (r : ℂ)) + (1 - (r : ℂ)) * (z + (r : ℂ)) *
        (h (z + (r : ℂ)) + h (z + (r : ℂ)) ^ 2 / 2 +
          (392 / 625 : ℂ) / (z + (r : ℂ)) ^ 4))
      (C := C / t ^ 2 + (t + 1) * (B / t ^ 2)) ?_
    · simpa using hh
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      exact ⟨hr.1.le, hr.2⟩
    have hunit : ‖(1 : ℂ) - (r : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg
        (sub_nonneg.mpr hr'.2)]
      linarith [hr'.1]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    calc
      _ ≤ C / t ^ 2 + 1 * (t + 1) * (B / t ^ 2) := by
        gcongr
        · exact hv r hr'
        · exact hxy r hr'
        · exact hforce r hr'
      _ = _ := by ring
  have hder : t * ‖deriv h z‖ ≤
      (t + 1) * (C / t ^ 2) + t * (C / t ^ 2) +
        (C / t ^ 2 + (t + 1) * (B / t ^ 2)) := by
    have hnhi := congrArg norm hi
    rw [norm_mul, hzn] at hnhi
    rw [hnhi]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ hI
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    exact add_le_add
      (mul_le_mul (hxy 1 ⟨by norm_num, le_rfl⟩) (hv 1 ⟨by norm_num, le_rfl⟩)
        (norm_nonneg _) (by linarith))
      (by simpa only [Complex.ofReal_zero, add_zero, hzn] using
        mul_le_mul_of_nonneg_left (hv 0 ⟨le_rfl, by norm_num⟩) (norm_nonneg z))
  have hc0 := hv 0 ⟨le_rfl, by norm_num⟩
  simp only [Complex.ofReal_zero, add_zero] at hc0
  refine ⟨hc0.trans (div_le_div_of_nonneg_right (by dsimp [B]; nlinarith [sq_nonneg C]) ht2.le), ?_⟩
  have hBp : 0 ≤ B := by dsimp [B]; positivity
  apply (le_div_iff₀ ht2).mpr
  apply (mul_le_mul_iff_right₀ ht0).mp
  have hd := hder
  field_simp at hd
  nlinarith [mul_nonneg hC.le (sub_nonneg.mpr ht1),
    mul_nonneg hBp (sub_nonneg.mpr ht1)]

end WP.Analysis.PainleveActualEntry
