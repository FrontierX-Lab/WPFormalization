import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleFullNormalization
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The genuine two-ray Airy integral, its derivatives and its entire Airy equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

def airyPlusRay : ℂ := exp ((Real.pi / 3 : ℝ) * I)
def airyMinusRay : ℂ := exp (-(Real.pi / 3 : ℝ) * I)

def airyMomentKernel (α : ℂ) (n : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  (-α * (r : ℂ)) ^ n * α * exp (-(r : ℂ) ^ 3 / 3 - z * α * r)

def airyMoment (α : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ r : ℝ in Ioi 0, airyMomentKernel α n z r

/-- Lower ray runs from infinity to zero, upper ray from zero to infinity. -/
def actualAi (z : ℂ) : ℂ :=
  (airyMoment airyPlusRay 0 z - airyMoment airyMinusRay 0 z) / (2 * Real.pi * I)

def actualAiPrime (z : ℂ) : ℂ :=
  (airyMoment airyPlusRay 1 z - airyMoment airyMinusRay 1 z) / (2 * Real.pi * I)

def airyMajorant (R : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Real.exp (6 * (R + 1) ^ 2) * r ^ n * Real.exp (-(1 / 6 : ℝ) * r ^ 3)

lemma airyPlusRay_norm : ‖airyPlusRay‖ = 1 := by
  rw [airyPlusRay, norm_exp]
  norm_num [mul_re]
lemma airyMinusRay_norm : ‖airyMinusRay‖ = 1 := by
  rw [airyMinusRay, norm_exp]
  norm_num [mul_re]

lemma airyPlusRay_cube : airyPlusRay ^ 3 = -1 := by
  rw [airyPlusRay, ← exp_nat_mul]
  convert! exp_pi_mul_I using 1
  congr 1
  push_cast
  ring

lemma airyMinusRay_cube : airyMinusRay ^ 3 = -1 := by
  rw [airyMinusRay, ← exp_nat_mul]
  have he : (3 : ℂ) * (-(Real.pi / 3 : ℝ) * I) = -((Real.pi : ℂ) * I) := by
    push_cast
    ring
  norm_num only [Nat.cast_ofNat] at *
  rw [he, exp_neg, exp_pi_mul_I]
  norm_num

lemma airy_cubic_bound {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    -r ^ 3 / 3 + R * r ≤ 6 * (R + 1) ^ 2 - r ^ 3 / 6 := by
  by_cases hh : r ≤ 6 * (R + 1)
  · have hm := mul_le_mul_of_nonneg_left hh hR
    nlinarith [pow_nonneg hr 3]
  · have hs : 6 * R ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
    have hm := mul_le_mul_of_nonneg_right hs hr
    nlinarith [sq_nonneg (R + 1)]

lemma airyMomentKernel_continuous (α : ℂ) (n : ℕ) (z : ℂ) :
    Continuous (airyMomentKernel α n z) := by
  unfold airyMomentKernel
  fun_prop

lemma airyMomentKernel_bound {α : ℂ} (hα : ‖α‖ = 1) {R : ℝ} (hR : 0 ≤ R)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) {r : ℝ} (hr : 0 ≤ r) :
    ‖airyMomentKernel α n z r‖ ≤ airyMajorant R n r := by
  have he : (-(r : ℂ) ^ 3 / 3 - z * α * r).re ≤ -r ^ 3 / 3 + R * r := by
    have hh : -(z * α * (r : ℂ)).re ≤ ‖z * α * (r : ℂ)‖ := by
      simpa only [neg_re, norm_neg] using Complex.re_le_norm (-(z * α * (r : ℂ)))
    rw [norm_mul, norm_mul, hα, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hh
    norm_num [sub_re, div_re, mul_re, ← Complex.ofReal_pow] at hh ⊢
    nlinarith
  rw [airyMomentKernel, norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, hα,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, one_mul, mul_one, norm_exp]
  calc
    _ ≤ r ^ n * Real.exp (6 * (R + 1) ^ 2 - r ^ 3 / 6) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr n)
      apply Real.exp_le_exp.mpr
      exact he.trans (airy_cubic_bound hR hr)
    _ = _ := by
      rw [show 6 * (R + 1) ^ 2 - r ^ 3 / 6 =
        6 * (R + 1) ^ 2 + (-(1 / 6 : ℝ) * r ^ 3) by ring, Real.exp_add]
      dsimp [airyMajorant]
      ring

lemma airyMajorant_integrable (R : ℝ) (n : ℕ) :
    IntegrableOn (airyMajorant R n) (Ioi 0) (volume : Measure ℝ) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 3)
    (b := (1 / 6 : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    (by norm_num) (by norm_num)
  have he : airyMajorant R n = fun r : ℝ => Real.exp (6 * (R + 1) ^ 2) *
      (r ^ (n : ℝ) * Real.exp (-(1 / 6 : ℝ) * r ^ (3 : ℝ))) := by
    funext r
    simp only [Real.rpow_natCast, airyMajorant]
    rw [Real.rpow_ofNat]
    ring
  rw [he]
  exact hh.const_mul _

lemma airyMoment_integrable {α : ℂ} (hα : ‖α‖ = 1) (n : ℕ) (z : ℂ) :
    IntegrableOn (airyMomentKernel α n z) (Ioi 0) := by
  apply (airyMajorant_integrable ‖z‖ n).mono'
    (airyMomentKernel_continuous α n z).aestronglyMeasurable.restrict
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact ae_of_all _ (fun r hr => airyMomentKernel_bound hα (norm_nonneg z) n le_rfl hr.le)

lemma airyMomentKernel_hasDerivAt (α : ℂ) (n : ℕ) (z : ℂ) (r : ℝ) :
    HasDerivAt (fun w => airyMomentKernel α n w r) (airyMomentKernel α (n + 1) z r) z := by
  apply (((((hasDerivAt_id z).mul_const α).mul_const (r : ℂ)).const_sub
    (-(r : ℂ) ^ 3 / 3)).cexp.const_mul ((-α * (r : ℂ)) ^ n * α)).congr_deriv
  dsimp [airyMomentKernel]
  rw [pow_succ]
  ring

lemma airyMoment_hasDerivAt {α : ℂ} (hα : ‖α‖ = 1) (n : ℕ) (z : ℂ) :
    HasDerivAt (airyMoment α n) (airyMoment α (n + 1) z) z := by
  let R := ‖z‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun w => (airyMomentKernel_continuous α n
      w).aestronglyMeasurable.restrict))
    (airyMoment_integrable hα n z)
    (airyMomentKernel_continuous α (n + 1) z).aestronglyMeasurable.restrict
    (show ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ ball z 1,
      ‖airyMomentKernel α (n + 1) w r‖ ≤ airyMajorant R (n + 1) r from by
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      refine ae_of_all _ (fun r hr w hw => ?_)
      apply airyMomentKernel_bound hα hR _ _ hr.le
      have ht := norm_sub_norm_le w z
      have hd : ‖w - z‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hw
      dsimp [R]
      linarith)
    (airyMajorant_integrable R (n + 1))
    (ae_of_all _ (fun r w _ => airyMomentKernel_hasDerivAt α n w r))
  exact hh.2

lemma actualAi_hasDerivAt (z : ℂ) : HasDerivAt actualAi (actualAiPrime z) z :=
  ((airyMoment_hasDerivAt airyPlusRay_norm 0 z).sub
    (airyMoment_hasDerivAt airyMinusRay_norm 0 z)).div_const _

lemma actualAiPrime_hasDerivAt (z : ℂ) :
    HasDerivAt actualAiPrime
      ((airyMoment airyPlusRay 2 z - airyMoment airyMinusRay 2 z) / (2 * Real.pi * I)) z :=
  ((airyMoment_hasDerivAt airyPlusRay_norm 1 z).sub
    (airyMoment_hasDerivAt airyMinusRay_norm 1 z)).div_const _

theorem actualAi_entire : AnalyticOnNhd ℂ actualAi univ :=
  (show Differentiable ℂ actualAi from fun z => (actualAi_hasDerivAt z).differentiableAt)
    |>.differentiableOn.analyticOnNhd isOpen_univ

theorem actualAiPrime_entire : AnalyticOnNhd ℂ actualAiPrime univ :=
  (show Differentiable ℂ actualAiPrime from fun z => (actualAiPrime_hasDerivAt
    z).differentiableAt)
    |>.differentiableOn.analyticOnNhd isOpen_univ

lemma airyRayExponential_tendsto {α : ℂ} (hα : ‖α‖ = 1) (z : ℂ) :
    Tendsto (fun r : ℝ => exp (-(r : ℂ) ^ 3 / 3 - z * α * r)) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => Real.exp (-(1 / 6 : ℝ) * r ^ 3)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : -(1 / 6 : ℝ) < 0))
  have hh : Tendsto (airyMajorant ‖z‖ 0) atTop (𝓝 0) := by
    convert! he.const_mul (Real.exp (6 * (‖z‖ + 1) ^ 2)) using 1
    · funext r
      simp only [airyMajorant, pow_zero, mul_one]
    · simp only [mul_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hh
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hb := airyMomentKernel_bound hα (norm_nonneg z) 0 le_rfl hr
  simpa only [airyMomentKernel, pow_zero, one_mul, norm_mul, hα] using hb

lemma airyMoment_second {α : ℂ} (hα : ‖α‖ = 1) (hcube : α ^ 3 = -1) (z : ℂ) :
    airyMoment α 2 z = z * airyMoment α 0 z - 1 := by
  let f := fun r : ℝ => exp (-(r : ℂ) ^ 3 / 3 - z * α * r)
  let d := fun r : ℝ => (-(r : ℂ) ^ 2 - z * α) * f r
  have hder (r : ℝ) : HasDerivAt f (d r) r := by
    have hb := (((((hasDerivAt_id r).ofReal_comp.pow 3).neg).div_const (3 : ℂ)).sub
      ((hasDerivAt_id r).ofReal_comp.const_mul (z * α))).cexp
    apply hb.congr_deriv
    dsimp [d, f]
    ring
  have he : (fun r => airyMomentKernel α 2 z r - z * airyMomentKernel α 0 z r) = d := by
    funext r
    dsimp [airyMomentKernel, d, f]
    linear_combination (r : ℂ) ^ 2 * exp (-(r : ℂ) ^ 3 / 3 - z * α * r) * hcube
  have hint : IntegrableOn d (Ioi 0) (volume : Measure ℝ) := by
    rw [← he]
    exact (airyMoment_integrable hα 2 z).sub ((airyMoment_integrable hα 0 z).const_mul z)
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hder r) hint
    (airyRayExponential_tendsto hα z)
  rw [← he, integral_sub (airyMoment_integrable hα 2 z)
    ((airyMoment_integrable hα 0 z).const_mul z), integral_const_mul] at hi
  have hf0 : f 0 = 1 := by simp only [f, ofReal_zero, zero_pow (by decide : 3 ≠ 0), neg_zero,
    zero_div, mul_zero, sub_self, exp_zero]
  rw [hf0, zero_sub] at hi
  change airyMoment α 2 z - z * airyMoment α 0 z = -1 at hi
  linear_combination hi

/-- The SAME convergent two-ray integral solves the whole complex Airy equation. -/
theorem actualAiPrime_ode (z : ℂ) : HasDerivAt actualAiPrime (z * actualAi z) z := by
  apply (actualAiPrime_hasDerivAt z).congr_deriv
  rw [airyMoment_second airyPlusRay_norm airyPlusRay_cube,
    airyMoment_second airyMinusRay_norm airyMinusRay_cube]
  dsimp [actualAi]
  ring

lemma actualAi_deriv (z : ℂ) : deriv actualAi z = actualAiPrime z := (actualAi_hasDerivAt z).deriv
lemma actualAi_second_deriv (z : ℂ) : deriv actualAiPrime z = z * actualAi z :=
  (actualAiPrime_ode z).deriv

end WP.Analysis.ActualAiry
