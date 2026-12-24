import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualQuinticImplicitBranch

/-! The actual fifth-root/implicit-branch phase inverse, with honest principal slit control. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainlevePhaseInverseActual
open Complex Set Filter Metric
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

def phaseScale (w : ℂ) : ℂ := ((5 / 4 : ℂ) * w) ^ (1 / 5 : ℂ)
def phaseEpsilon (x w : ℂ) : ℂ := (5 / 4 : ℂ) * x / phaseScale w ^ 4
def phaseRoot (x w : ℂ) : ℂ := phaseScale w * quinticBranch (phaseEpsilon x w)
def actualPhaseInverse (x w : ℂ) : ℂ := phaseRoot x w ^ 2

lemma phaseScale_pow (w : ℂ) : phaseScale w ^ 5 = (5 / 4 : ℂ) * w := by
  rw [phaseScale, ← Complex.cpow_mul_nat]
  norm_num

lemma phaseScale_ne_zero {w : ℂ} (hw : w ≠ 0) : phaseScale w ≠ 0 := by
  intro ha
  have hp := phaseScale_pow w
  rw [ha, zero_pow (by decide : 5 ≠ 0)] at hp
  exact mul_ne_zero (by norm_num : (5 / 4 : ℂ) ≠ 0) hw hp.symm

lemma phaseScale_norm_pow (w : ℂ) : ‖phaseScale w‖ ^ 5 = 5 / 4 * ‖w‖ := by
  have he := congrArg norm (phaseScale_pow w)
  simpa only [norm_pow, norm_mul, norm_div, Complex.norm_ofNat] using he

lemma phaseScale_analytic {w : ℂ} (hw : 0 < w.re) : AnalyticAt ℂ phaseScale w := by
  have hd : DifferentiableOn ℂ phaseScale {z : ℂ | 0 < z.re} := by
    intro z hz
    exact ((differentiableAt_id.const_mul (5 / 4 : ℂ)).cpow_const
      (Or.inl (by simpa using mul_pos (by norm_num : (0 : ℝ) < 5 / 4) hz)))
      |>.differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) w hw

lemma phaseScale_re_lower {w : ℂ} (hw : 0 < w.re) :
    ‖phaseScale w‖ / 2 ≤ (phaseScale w).re := by
  let b : ℂ := (5 / 4 : ℂ) * w
  have hb : 0 < b.re := by
    dsimp [b]
    simpa using mul_pos (by norm_num : (0 : ℝ) < 5 / 4) hw
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hb.le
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

lemma phaseEpsilon_analytic (x : ℂ) {w : ℂ} (hw : 0 < w.re) :
    AnalyticAt ℂ (phaseEpsilon x) w := by
  exact analyticAt_const.div ((phaseScale_analytic hw).pow 4)
    (pow_ne_zero 4 (phaseScale_ne_zero (w := w) (by intro h; simp [h] at hw)))

lemma phaseRoot_analytic {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : AnalyticAt ℂ (phaseRoot x) w :=
  (phaseScale_analytic hw).mul ((quinticBranch_spec he).1.comp (phaseEpsilon_analytic x hw))

lemma actualPhaseInverse_analytic {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : AnalyticAt ℂ (actualPhaseInverse x) w :=
  (phaseRoot_analytic hw he).pow 2

lemma phaseRoot_re_pos {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : 0 < (phaseRoot x w).re := by
  have ha0 := phaseScale_ne_zero (w := w) (by intro h; simp [h] at hw)
  have hn := norm_pos_iff.mpr ha0
  have hc := (quinticBranch_spec he).2.2
  have hp : ‖phaseScale w * (quinticBranch (phaseEpsilon x w) - 1)‖ < ‖phaseScale w‖ / 8 := by
    rw [norm_mul]
    nlinarith
  have hre := (abs_re_le_norm (phaseScale w * (quinticBranch (phaseEpsilon x w) - 1)))
  have hsplit : phaseRoot x w = phaseScale w +
      phaseScale w * (quinticBranch (phaseEpsilon x w) - 1) := by unfold phaseRoot; ring
  rw [hsplit, Complex.add_re]
  have hl := phaseScale_re_lower hw
  have hr := neg_abs_le (phaseScale w * (quinticBranch (phaseEpsilon x w) - 1)).re
  linarith

lemma square_mem_slit_of_re_pos {t : ℂ} (ht : 0 < t.re) : t ^ 2 ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases hi : t.im = 0
  · left
    simp only [pow_two, Complex.mul_re, hi, zero_mul, sub_zero]
    positivity
  · right
    rw [pow_two, Complex.mul_im,
      show t.re * t.im + t.im * t.re = 2 * t.re * t.im by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht.ne') hi

lemma branchRoot_square_of_re_pos {t : ℂ} (ht : 0 < t.re) : branchRoot (t ^ 2) = t := by
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ht)
  simpa only [branchRoot, one_div] using
    Complex.pow_cpow_ofNat_inv (abs_lt.mp ha).1 (abs_lt.mp ha).2.le

lemma actualPhaseInverse_slit {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) : actualPhaseInverse x w ∈ slitPlane :=
  square_mem_slit_of_re_pos (phaseRoot_re_pos hw he)

lemma actualPhaseInverse_root {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    branchRoot (actualPhaseInverse x w) = phaseRoot x w :=
  branchRoot_square_of_re_pos (phaseRoot_re_pos hw he)

lemma phaseRoot_norm_bounds {x w : ℂ} (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    ‖phaseScale w‖ / 2 ≤ ‖phaseRoot x w‖ ∧ ‖phaseRoot x w‖ ≤ 2 * ‖phaseScale w‖ := by
  have hb := quinticBranch_norm_bounds he
  rw [phaseRoot, norm_mul]
  constructor <;> nlinarith [norm_nonneg (phaseScale w)]

lemma actualPhaseInverse_norm_bounds {x w : ℂ}
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    ‖phaseScale w‖ ^ 2 / 4 ≤ ‖actualPhaseInverse x w‖ ∧
      ‖actualPhaseInverse x w‖ ≤ 4 * ‖phaseScale w‖ ^ 2 := by
  have hb := phaseRoot_norm_bounds he
  rw [actualPhaseInverse, norm_pow]
  constructor <;> nlinarith [norm_nonneg (phaseScale w), norm_nonneg (phaseRoot x w)]

/-- The actual principal-branch phase inverse, not a caller-supplied inverse certificate. -/
theorem actualPhaseInverse_identity {x w : ℂ} (hw : 0 < w.re)
    (he : ‖phaseEpsilon x w‖ < quinticBranchRadius) :
    infinityTheta x (actualPhaseInverse x w) = w := by
  have ha := phaseScale_ne_zero (w := w) (by intro h; simp [h] at hw)
  have hp := (quinticBranch_spec he).2.1
  have hm := congrArg (fun z : ℂ => (4 / 5 : ℂ) * phaseScale w ^ 5 * z) hp
  have ht : (4 / 5 : ℂ) * phaseScale w ^ 5 *
      ((quinticBranch (phaseEpsilon x w)) ^ 5 + phaseEpsilon x w *
        quinticBranch (phaseEpsilon x w)) =
      (4 / 5 : ℂ) * phaseRoot x w ^ 5 + x * phaseRoot x w := by
    unfold phaseRoot phaseEpsilon
    field_simp [ha]
  rw [ht, mul_one] at hm
  rw [infinityTheta_root_form, actualPhaseInverse_root hw he, hm, phaseScale_pow]
  ring

end WP.Analysis.PainlevePhaseInverseActual
