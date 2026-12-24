import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPrincipalPhaseInverse
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPositiveRayKernel

/-! A true far-right-half-plane inverse and the SAME actual residual pulled back to phase time. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainlevePhaseInverseActual
open Complex Set Filter Metric
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

def phaseInverseThreshold (k : ℤ) (x : ℂ) : ℝ :=
  2 + 5 * ‖x‖ / quinticBranchRadius + 4 * infinityTailRadius k x + 32 * ‖x‖

def phaseInverseRadius (k : ℤ) (x : ℂ) : ℝ := phaseInverseThreshold k x ^ 5

def pulledPhaseResidual (k : ℤ) (x w : ℂ) : Mat2 :=
  deriv (actualPhaseInverse x) w • infinityR5 k x (actualPhaseInverse x w)

def phaseResidualBound (k : ℤ) (x : ℂ) : ℝ := 384 * infinityEBound k x

lemma phaseInverseThreshold_bounds (k : ℤ) (x : ℂ) :
    2 ≤ phaseInverseThreshold k x ∧
      5 * ‖x‖ / quinticBranchRadius ≤ phaseInverseThreshold k x ∧
      4 * infinityTailRadius k x ≤ phaseInverseThreshold k x ∧
      32 * ‖x‖ ≤ phaseInverseThreshold k x := by
  have htail : 0 ≤ infinityTailRadius k x := by unfold infinityTailRadius; positivity
  have hd := quinticBranchRadius_pos
  have hx := norm_nonneg x
  have hq : 0 ≤ 5 * ‖x‖ / quinticBranchRadius := by positivity
  unfold phaseInverseThreshold
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

lemma phaseInverseRadius_pos (k : ℤ) (x : ℂ) : 0 < phaseInverseRadius k x := by
  exact pow_pos (lt_of_lt_of_le (by norm_num) (phaseInverseThreshold_bounds k x).1) 5

lemma phaseScale_large {k : ℤ} {x w : ℂ} (hw : phaseInverseRadius k x < w.re) :
    phaseInverseThreshold k x < ‖phaseScale w‖ := by
  have hnorm : w.re ≤ ‖w‖ := (le_abs_self _).trans (abs_re_le_norm w)
  have h5 : phaseInverseThreshold k x ^ 5 < ‖phaseScale w‖ ^ 5 := by
    rw [phaseScale_norm_pow]
    change phaseInverseThreshold k x ^ 5 < w.re at hw
    nlinarith [norm_nonneg w]
  by_contra! hu
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hu 5)) h5

lemma phaseInverse_ready {k : ℤ} {x w : ℂ} (hw : phaseInverseRadius k x < w.re) :
    0 < w.re ∧ ‖phaseEpsilon x w‖ < quinticBranchRadius ∧
      infinityTailRadius k x ≤ ‖actualPhaseInverse x w‖ ∧
      1 < ‖phaseRoot x w‖ ∧ ‖x‖ ≤ ‖phaseRoot x w‖ ^ 4 := by
  have hM := phaseInverseThreshold_bounds k x
  have hu := phaseScale_large hw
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
  exact ⟨(phaseInverseRadius_pos k x).trans hw, he, by linarith [hM.2.2.1], ht1,
    by linarith [hM.2.2.2]⟩

lemma actualPhaseInverse_hasDerivAt {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    HasDerivAt (actualPhaseInverse x)
      (2 * branchRoot (actualPhaseInverse x w) ^ 3 +
        x / (2 * branchRoot (actualPhaseInverse x w)))⁻¹ w := by
  have hD := (actualPhaseInverse_analytic hw he).differentiableAt.hasDerivAt
  have hT := infinityTheta_hasDerivAt x (actualPhaseInverse_slit hw he)
  have hNear : (fun z => infinityTheta x (actualPhaseInverse x z)) =ᶠ[𝓝 w] id := by
    have hr : ∀ᶠ z : ℂ in 𝓝 w, 0 < z.re :=
      (Complex.continuous_re.continuousAt).eventually_const_lt hw
    have hep : ∀ᶠ z : ℂ in 𝓝 w, ‖phaseEpsilon x z‖ < quinticBranchRadius :=
      (phaseEpsilon_analytic x hw).continuousAt.norm.eventually_lt_const he
    filter_upwards [hr, hep] with z hz hze
    exact actualPhaseInverse_identity hz hze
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

lemma phaseTheta_derivative_lower {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) (hx : ‖x‖ ≤ ‖phaseRoot x w‖ ^ 4) :
    ‖phaseRoot x w‖ ^ 3 ≤
      ‖2 * branchRoot (actualPhaseInverse x w) ^ 3 +
        x / (2 * branchRoot (actualPhaseInverse x w))‖ := by
  rw [actualPhaseInverse_root hw he]
  have ht : 0 < ‖phaseRoot x w‖ :=
    norm_pos_iff.mpr (by intro h; simpa [h] using phaseRoot_re_pos hw he)
  have hq : ‖x‖ / (2 * ‖phaseRoot x w‖) ≤ ‖phaseRoot x w‖ ^ 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * ‖phaseRoot x w‖)).mpr
    nlinarith [pow_nonneg ht.le 4]
  have hh := norm_sub_norm_le (2 * phaseRoot x w ^ 3) (-x / (2 * phaseRoot x w))
  norm_num only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat] at hh
  simp only [neg_div, sub_neg_eq_add] at hh
  linarith

lemma phaseScale_norm_power (w : ℂ) (m : ℕ) :
    ‖phaseScale w‖ ^ m = (5 / 4 * ‖w‖) ^ (m / 5 : ℝ) := by
  rw [← phaseScale_norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num only [Nat.cast_ofNat]
  rw [show (5 : ℝ) * (m / 5) = m by ring, Real.rpow_natCast]

lemma actualPhaseInverse_w_norm_bounds {k : ℤ} {x w : ℂ}
    (hw : phaseInverseRadius k x < w.re) :
    ‖w‖ ^ (2 / 5 : ℝ) / 4 ≤ ‖actualPhaseInverse x w‖ ∧
      ‖actualPhaseInverse x w‖ ≤ 4 * (5 / 4 : ℝ) ^ (2 / 5 : ℝ) * ‖w‖ ^ (2 / 5 : ℝ) := by
  have hr := phaseInverse_ready hw
  have hb := actualPhaseInverse_norm_bounds hr.2.1
  rw [phaseScale_norm_power w 2] at hb
  constructor
  · have hp : ‖w‖ ^ (2 / 5 : ℝ) ≤ (5 / 4 * ‖w‖) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (by nlinarith [norm_nonneg w]) (by norm_num)
    linarith
  · rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg w)] at hb
    exact hb.2.trans_eq (by ring)

lemma pulledPhaseResidual_bound {k : ℤ} {x w : ℂ} (hw : phaseInverseRadius k x < w.re) :
    ‖pulledPhaseResidual k x w‖ ≤ phaseResidualBound k x * ‖w‖ ^ (-6 / 5 : ℝ) := by
  have hr := phaseInverse_ready hw
  have hslit := actualPhaseInverse_slit hr.1 hr.2.1
  have hD := actualPhaseInverse_hasDerivAt hr.1 hr.2.1
  have ht : 0 < ‖phaseRoot x w‖ := by linarith [hr.2.2.2.1]
  have hu : 0 < ‖phaseScale w‖ :=
    norm_pos_iff.mpr (phaseScale_ne_zero (w := w) (by intro h; simp [h] at hr))
  have ht3 := pow_pos ht 3
  have hd := phaseTheta_derivative_lower hr.1 hr.2.1 hr.2.2.2.2
  have hInv : ‖deriv (actualPhaseInverse x) w‖ ≤ (‖phaseRoot x w‖ ^ 3)⁻¹ := by
    rw [hD.deriv, norm_inv]
    exact inv_anti₀ ht3 hd
  have hR := infinityR5_uniform_tail_bound (k := k) (x := x) (slitPlane_ne_zero hslit) hr.2.2.1
  rw [← branchRoot_norm_inv_cube, actualPhaseInverse_root hr.1 hr.2.1] at hR
  have hb : ‖pulledPhaseResidual k x w‖ ≤ 6 * infinityEBound k x / ‖phaseRoot x w‖ ^ 6 := by
    unfold pulledPhaseResidual
    rw [norm_smul]
    calc
      _ ≤ (‖phaseRoot x w‖ ^ 3)⁻¹ *
          (6 * infinityEBound k x * (‖phaseRoot x w‖ ^ 3)⁻¹) :=
        mul_le_mul hInv hR (norm_nonneg _) (inv_nonneg.mpr ht3.le)
      _ = _ := by ring
  have hroots := phaseRoot_norm_bounds hr.2.1
  have h6 : ‖phaseScale w‖ ^ 6 ≤ 64 * ‖phaseRoot x w‖ ^ 6 := by
    calc
      _ ≤ (2 * ‖phaseRoot x w‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 6
      _ = _ := by ring
  have hb2 : ‖pulledPhaseResidual k x w‖ ≤ 384 * infinityEBound k x / ‖phaseScale w‖ ^ 6 := by
    apply hb.trans
    apply (div_le_div_iff₀ (pow_pos ht 6) (pow_pos hu 6)).mpr
    nlinarith [mul_nonneg (infinityEBound_nonneg k x) (sub_nonneg.mpr h6)]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h; simp [h] at hr)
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

lemma actual_phase_derivative_ne_zero {k : ℤ} {x w : ℂ}
    (hw : phaseInverseRadius k x < w.re) :
    deriv (infinityTheta x) (actualPhaseInverse x w) ≠ 0 := by
  have hr := phaseInverse_ready hw
  have ht := infinityTheta_hasDerivAt x (actualPhaseInverse_slit hr.1 hr.2.1)
  rw [ht.deriv]
  have hl := phaseTheta_derivative_lower hr.1 hr.2.1 hr.2.2.2.2
  have hp : 0 < ‖phaseRoot x w‖ ^ 3 := pow_pos (by linarith [hr.2.2.2.1]) 3
  exact norm_pos_iff.mp (hp.trans_le hl)

lemma pulledPhaseResidual_analytic {k : ℤ} {x w : ℂ}
    (hw : phaseInverseRadius k x < w.re) : AnalyticAt ℂ (pulledPhaseResidual k x) w := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have hNear : ∀ᶠ z : ℂ in 𝓝 w, phaseInverseRadius k x < z.re :=
    Complex.continuous_re.continuousAt.eventually_const_lt hw
  filter_upwards [hNear] with z hz
  have hr := phaseInverse_ready hz
  have ha := actualPhaseInverse_analytic hr.1 hr.2.1
  have hslit := actualPhaseInverse_slit hr.1 hr.2.1
  have hdet : Matrix.det (infinityF5 k x (actualPhaseInverse x z)) ≠ 0 := by
    have he := congrArg Matrix.det (infinityF5_inverse_tail hr.2.2.1).1
    rw [Matrix.det_mul, Matrix.det_one] at he
    intro hd
    rw [hd, mul_zero] at he
    exact zero_ne_one he
  have hR := PainleveRayActual.actualResidual_differentiableAt hslit hdet
  exact ha.deriv.differentiableAt.smul (hR.comp z ha.differentiableAt)

/-- Actual holomorphic inverse and SAME residual, internally supplied on a true half-plane. -/
theorem exists_actual_inverse_phase_residual (k : ℤ) {x : ℂ}
    (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∃ lam : ℂ → ℂ,
      AnalyticOnNhd ℂ lam {w : ℂ | R < w.re} ∧
      AnalyticOnNhd ℂ (fun w => deriv lam w • infinityR5 k x (lam w)) {w : ℂ | R < w.re} ∧
      (∀ w : ℂ, R < w.re → lam w ∈ slitPlane ∧ infinityTheta x (lam w) = w ∧
        deriv (infinityTheta x) (lam w) ≠ 0 ∧
        HasDerivAt lam (2 * branchRoot (lam w) ^ 3 + x / (2 * branchRoot (lam w)))⁻¹ w ∧
        ‖w‖ ^ (2 / 5 : ℝ) / 4 ≤ ‖lam w‖ ∧
        ‖lam w‖ ≤ 4 * (5 / 4 : ℝ) ^ (2 / 5 : ℝ) * ‖w‖ ^ (2 / 5 : ℝ) ∧
        ‖deriv lam w • infinityR5 k x (lam w)‖ ≤ C * ‖w‖ ^ (-6 / 5 : ℝ)) := by
  refine ⟨phaseInverseRadius k x, phaseResidualBound k x, phaseInverseRadius_pos k x,
    by exact mul_nonneg (by norm_num) (infinityEBound_nonneg k x), actualPhaseInverse x, ?_, ?_, ?_⟩
  · exact fun _ hw => actualPhaseInverse_analytic (phaseInverse_ready hw).1
      (phaseInverse_ready hw).2.1
  · exact fun _ hw => pulledPhaseResidual_analytic hw
  · intro w hw
    have hr := phaseInverse_ready hw
    exact ⟨actualPhaseInverse_slit hr.1 hr.2.1, actualPhaseInverse_identity hr.1 hr.2.1,
      actual_phase_derivative_ne_zero hw, actualPhaseInverse_hasDerivAt hr.1 hr.2.1,
      (actualPhaseInverse_w_norm_bounds hw).1,
      (actualPhaseInverse_w_norm_bounds hw).2, pulledPhaseResidual_bound hw⟩

end WP.Analysis.PainlevePhaseInverseActual
