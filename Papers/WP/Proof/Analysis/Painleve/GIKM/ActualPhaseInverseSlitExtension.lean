import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInversePhaseResidual

/-! SAME phase inverse and residual on the large principal slit domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainlevePhaseInverseActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma positive_scale_slit {w : ℂ} (hw : w ∈ slitPlane) : (5 / 4 : ℂ) * w ∈ slitPlane := by
  rcases hw with hr | hi
  · left
    simpa using mul_pos (by norm_num : (0 : ℝ) < 5 / 4) hr
  · right
    simpa using mul_ne_zero (by norm_num : (5 / 4 : ℝ) ≠ 0) hi

lemma phaseScale_analytic_slit {w : ℂ} (hw : w ∈ slitPlane) : AnalyticAt ℂ phaseScale w := by
  have hd : DifferentiableOn ℂ phaseScale slitPlane := by
    intro z hz
    exact ((differentiableAt_id.const_mul (5 / 4 : ℂ)).cpow_const (positive_scale_slit hz))
      |>.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_slitPlane w hw

lemma phaseScale_re_lower_slit {w : ℂ} (hw : w ∈ slitPlane) :
    ‖phaseScale w‖ / 2 ≤ (phaseScale w).re := by
  let b : ℂ := (5 / 4 : ℂ) * w
  have hb0 : b ≠ 0 := mul_ne_zero (by norm_num) (slitPlane_ne_zero hw)
  have ha := Complex.abs_arg_le_pi b
  have hCos : 1 / 2 ≤ Real.cos (b.arg / 5) := by
    have hh : |b.arg / 5| ≤ Real.pi / 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith [Real.pi_pos]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (b.arg / 5))
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) hh
    simpa only [Real.cos_abs, Real.cos_pi_div_three] using hc
  have he : phaseScale w = Complex.exp (Complex.log b * (1 / 5 : ℂ)) :=
    Complex.cpow_def_of_ne_zero hb0 _
  rw [he, Complex.norm_exp, Complex.exp_re]
  have hi : (Complex.log b * (1 / 5 : ℂ)).im = b.arg / 5 := by
    simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
  rw [hi]
  nlinarith [Real.exp_pos (Complex.log b * (1 / 5 : ℂ)).re]

lemma phaseEpsilon_analytic_slit (x : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    AnalyticAt ℂ (phaseEpsilon x) w := by
  exact analyticAt_const.div ((phaseScale_analytic_slit hw).pow 4)
    (pow_ne_zero 4 (phaseScale_ne_zero (slitPlane_ne_zero hw)))

lemma phaseRoot_analytic_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : AnalyticAt ℂ (phaseRoot x) w :=
  (phaseScale_analytic_slit hw).mul ((quinticBranch_spec he).1.comp (phaseEpsilon_analytic_slit x
      hw))

lemma actualPhaseInverse_analytic_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : AnalyticAt ℂ (actualPhaseInverse x) w :=
  (phaseRoot_analytic_slit hw he).pow 2

lemma phaseRoot_re_pos_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : 0 < (phaseRoot x w).re := by
  have ha0 := phaseScale_ne_zero (slitPlane_ne_zero hw)
  have hn := norm_pos_iff.mpr ha0
  have hc := (quinticBranch_spec he).2.2
  have hp : ‖phaseScale w * (quinticBranch (phaseEpsilon x w) - 1)‖ < ‖phaseScale w‖ / 8 := by
    rw [norm_mul]
    nlinarith
  have hre := (abs_re_le_norm (phaseScale w * (quinticBranch (phaseEpsilon x w) - 1)))
  have hsplit : phaseRoot x w = phaseScale w +
      phaseScale w * (quinticBranch (phaseEpsilon x w) - 1) := by unfold phaseRoot; ring
  rw [hsplit, Complex.add_re]
  have hl := phaseScale_re_lower_slit hw
  have hr := neg_abs_le (phaseScale w * (quinticBranch (phaseEpsilon x w) - 1)).re
  linarith

lemma actualPhaseInverse_maps_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : actualPhaseInverse x w ∈ slitPlane :=
  square_mem_slit_of_re_pos (phaseRoot_re_pos_slit hw he)

lemma actualPhaseInverse_root_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    branchRoot (actualPhaseInverse x w) = phaseRoot x w :=
  branchRoot_square_of_re_pos (phaseRoot_re_pos_slit hw he)

theorem actualPhaseInverse_identity_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    infinityTheta x (actualPhaseInverse x w) = w := by
  have ha := phaseScale_ne_zero (slitPlane_ne_zero hw)
  have hp := (quinticBranch_spec he).2.1
  have hm := congrArg (fun z : ℂ => (4 / 5 : ℂ) * phaseScale w ^ 5 * z) hp
  have ht : (4 / 5 : ℂ) * phaseScale w ^ 5 *
      ((quinticBranch (phaseEpsilon x w)) ^ 5 + phaseEpsilon x w *
        quinticBranch (phaseEpsilon x w)) =
      (4 / 5 : ℂ) * phaseRoot x w ^ 5 + x * phaseRoot x w := by
    unfold phaseRoot phaseEpsilon
    field_simp [ha]
  rw [ht, mul_one] at hm
  rw [infinityTheta_root_form, actualPhaseInverse_root_slit hw he, hm, phaseScale_pow]
  ring

lemma phaseInverse_annular_ready {k : ℤ} {x w : ℂ} (hw : phaseInverseRadius k x < ‖w‖) :
    ‖phaseEpsilon x w‖ < quinticBranchRadius ∧
      infinityTailRadius k x ≤ ‖actualPhaseInverse x w‖ ∧
      1 < ‖phaseRoot x w‖ ∧ ‖x‖ ≤ ‖phaseRoot x w‖ ^ 4 := by
  have hM := phaseInverseThreshold_bounds k x
  have h5 : phaseInverseThreshold k x ^ 5 < ‖phaseScale w‖ ^ 5 := by
    rw [phaseScale_norm_pow]
    change phaseInverseThreshold k x ^ 5 < ‖w‖ at hw
    nlinarith [norm_nonneg w]
  have hu : phaseInverseThreshold k x < ‖phaseScale w‖ := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 5)) h5
  have hu1 : 1 ≤ ‖phaseScale w‖ := by linarith
  have hu0 : 0 < ‖phaseScale w‖ := by linarith
  have hd := quinticBranchRadius_pos
  have hp4 : ‖phaseScale w‖ ≤ ‖phaseScale w‖ ^ 4 := le_self_pow₀ hu1 (by decide)
  have hx : 5 * ‖x‖ < ‖phaseScale w‖ * quinticBranchRadius :=
    (div_lt_iff₀ hd).mp (hM.2.1.trans_lt hu)
  have he : ‖phaseEpsilon x w‖ < quinticBranchRadius := by
    rw [phaseEpsilon, norm_div, norm_mul, norm_pow]
    norm_num only [norm_div, Complex.norm_ofNat]
    apply (div_lt_iff₀ (pow_pos hu0 4)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp4 hd.le, norm_nonneg x]
  have hb := phaseRoot_norm_bounds he
  have hbn := actualPhaseInverse_norm_bounds he
  have ht1 : 1 < ‖phaseRoot x w‖ := by linarith
  have ht4 : ‖phaseRoot x w‖ ≤ ‖phaseRoot x w‖ ^ 4 :=
    le_self_pow₀ ht1.le (by decide)
  have hu2 : ‖phaseScale w‖ ≤ ‖phaseScale w‖ ^ 2 := le_self_pow₀ hu1 (by decide)
  exact ⟨he, by linarith [hM.2.2.1], ht1,
    by linarith [hM.2.2.2]⟩

lemma actualPhaseInverse_hasDerivAt_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    HasDerivAt (actualPhaseInverse x)
      (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
        x / (2 * branchRoot (actualPhaseInverse x w)))⁻¹ w := by
  have hD := (actualPhaseInverse_analytic_slit hw he).differentiableAt.hasDerivAt
  have hT := infinityTheta_hasDerivAt x (actualPhaseInverse_maps_slit hw he)
  have hNear : (fun z => infinityTheta x (actualPhaseInverse x z)) =ᶠ[𝓝 w] id := by
    have hr : ∀ᶠ z : ℂ in 𝓝 w, z ∈ slitPlane := isOpen_slitPlane.mem_nhds hw
    have hep : ∀ᶠ z : ℂ in 𝓝 w, ‖phaseEpsilon x z‖ < quinticBranchRadius :=
      (phaseEpsilon_analytic_slit x hw).continuousAt.norm.eventually_lt_const he
    filter_upwards [hr, hep] with z hz hze
    exact actualPhaseInverse_identity_slit hz hze
  have hEq := ((hT.comp w hD).congr_of_eventuallyEq hNear.symm).unique (hasDerivAt_id w)
  have hNonzero : 2 * branchRoot (actualPhaseInverse x w) ^ 3 +
      x / (2 * branchRoot (actualPhaseInverse x w)) ≠ 0 := by
    intro hz
    simp only [hz, zero_mul] at hEq
    exact zero_ne_one hEq
  apply hD.congr_deriv
  apply mul_left_cancel₀ hNonzero
  rw [mul_inv_cancel₀ hNonzero]
  exact hEq

lemma phaseTheta_derivative_lower_slit {x w : ℂ} (hw : w ∈ slitPlane)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) (hx : ‖x‖ ≤ ‖phaseRoot x w‖ ^ 4) :
    ‖phaseRoot x w‖ ^ 3 ≤
      ‖2 * branchRoot (actualPhaseInverse x w) ^ 3 +
        x / (2 * branchRoot (actualPhaseInverse x w))‖ := by
  rw [actualPhaseInverse_root_slit hw he]
  have ht : 0 < ‖phaseRoot x w‖ :=
    norm_pos_iff.mpr (by intro h; simpa [h] using phaseRoot_re_pos_slit hw he)
  have hq : ‖x‖ / (2 * ‖phaseRoot x w‖) ≤ ‖phaseRoot x w‖ ^ 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * ‖phaseRoot x w‖)).mpr
    nlinarith [pow_nonneg ht.le 4]
  have hh := norm_sub_norm_le (2 * phaseRoot x w ^ 3) (-x / (2 * phaseRoot x w))
  norm_num only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat] at hh
  simp only [neg_div, sub_neg_eq_add] at hh
  linarith

lemma pulledPhaseResidual_bound_slit {k : ℤ} {x w : ℂ} (hs : w ∈ slitPlane)
    (hw : phaseInverseRadius k x < ‖w‖) :
    ‖pulledPhaseResidual k x w‖ ≤ phaseResidualBound k x * ‖w‖ ^ (-6 / 5 : ℝ) := by
  have hr := phaseInverse_annular_ready hw
  have hslit := actualPhaseInverse_maps_slit hs hr.1
  have hD := actualPhaseInverse_hasDerivAt_slit hs hr.1
  have ht : 0 < ‖phaseRoot x w‖ := by linarith [hr.2.2.1]
  have hu : 0 < ‖phaseScale w‖ :=
    norm_pos_iff.mpr (phaseScale_ne_zero (w := w) (slitPlane_ne_zero hs))
  have ht3 := pow_pos ht 3
  have hd := phaseTheta_derivative_lower_slit hs hr.1 hr.2.2.2
  have hInv : ‖deriv (actualPhaseInverse x) w‖ ≤ (‖phaseRoot x w‖ ^ 3)⁻¹ := by
    rw [hD.deriv, norm_inv]
    exact inv_anti₀ ht3 hd
  have hR := infinityR5_uniform_tail_bound (k := k) (x := x) (slitPlane_ne_zero hslit) hr.2.1
  rw [← branchRoot_norm_inv_cube, actualPhaseInverse_root_slit hs hr.1] at hR
  have hb : ‖pulledPhaseResidual k x w‖ ≤ 6 * infinityEBound k x / ‖phaseRoot x w‖ ^ 6 := by
    unfold pulledPhaseResidual
    rw [norm_smul]
    calc
      _ ≤ (‖phaseRoot x w‖ ^ 3)⁻¹ *
          (6 * infinityEBound k x * (‖phaseRoot x w‖ ^ 3)⁻¹) :=
        mul_le_mul hInv hR (norm_nonneg _) (inv_nonneg.mpr ht3.le)
      _ = _ := by ring
  have hroots := phaseRoot_norm_bounds hr.1
  have h6 : ‖phaseScale w‖ ^ 6 ≤ 64 * ‖phaseRoot x w‖ ^ 6 := by
    calc
      _ ≤ (2 * ‖phaseRoot x w‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 6
      _ = _ := by ring
  have hb2 : ‖pulledPhaseResidual k x w‖ ≤ 384 * infinityEBound k x / ‖phaseScale w‖ ^ 6 := by
    apply hb.trans
    apply (div_le_div_iff₀ (pow_pos ht 6) (pow_pos hu 6)).mpr
    nlinarith [mul_nonneg (infinityEBound_nonneg k x) (sub_nonneg.mpr h6)]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (slitPlane_ne_zero hs)
  have hpow : (‖phaseScale w‖ ^ 6)⁻¹ = (5 / 4 * ‖w‖) ^ (-6 / 5 : ℝ) := by
    rw [phaseScale_norm_power w 6,
      show (-6 / 5 : ℝ) = -(6 / 5 : ℝ) by ring,
      Real.rpow_neg (by positivity : 0 ≤ 5 / 4 * ‖w‖)]
    norm_num
  calc
    _ ≤ 384 * infinityEBound k x * (‖phaseScale w‖ ^ 6)⁻¹ := by
      simpa only [div_eq_mul_inv] using hb2
    _ = 384 * infinityEBound k x * (5 / 4 * ‖w‖) ^ (-6 / 5 : ℝ) := by rw [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hw0 (by nlinarith [norm_nonneg w]) (by norm_num))
      (mul_nonneg (by norm_num) (infinityEBound_nonneg k x))

lemma pulledPhaseResidual_analytic_slit {k : ℤ} {x w : ℂ}
    (hs : w ∈ slitPlane)
    (hw : phaseInverseRadius k x < ‖w‖) : AnalyticAt ℂ (pulledPhaseResidual k x) w := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have hsNear : ∀ᶠ z : ℂ in 𝓝 w, z ∈ slitPlane := isOpen_slitPlane.mem_nhds hs
  have hnNear : ∀ᶠ z : ℂ in 𝓝 w, phaseInverseRadius k x < ‖z‖ :=
    continuous_norm.continuousAt.eventually_const_lt hw
  have hNear := hsNear.and hnNear
  filter_upwards [hNear] with z hz
  have hr := phaseInverse_annular_ready hz.2
  have ha := actualPhaseInverse_analytic_slit hz.1 hr.1
  have hslit := actualPhaseInverse_maps_slit hz.1 hr.1
  have hdet : Matrix.det (infinityF5 k x (actualPhaseInverse x z)) ≠ 0 := by
    have he := congrArg Matrix.det (infinityF5_inverse_tail hr.2.1).1
    rw [Matrix.det_mul, Matrix.det_one] at he
    intro hd
    rw [hd, mul_zero] at he
    exact zero_ne_one he
  have hR := PainleveRayActual.actualResidual_differentiableAt hslit hdet
  exact ha.deriv.differentiableAt.smul (hR.comp z ha.differentiableAt)

end WP.Analysis.PainlevePhaseInverseActual
