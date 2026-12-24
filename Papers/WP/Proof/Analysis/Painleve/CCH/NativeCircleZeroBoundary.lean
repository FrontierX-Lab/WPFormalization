import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCirclePeriod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual frozen lift extends continuously in the energy parameter to
zero at each real time. Its square controls the whole approaching family. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

lemma circleFiberRatio_zero_regular (t : ℝ) :
    0 ≤ (circleFiberRatio 0 (t : ℂ)).re ∨
      (circleFiberRatio 0 (t : ℂ)).im ≠ 0 := by
  let u := circleCoordinate (t : ℂ)
  let q := circleFiberRatio 0 (t : ℂ)
  by_contra hb
  have hb' : q.re < 0 ∧ q.im = 0 := by
    change ¬(0 ≤ q.re ∨ q.im ≠ 0) at hb
    push Not at hb
    exact hb
  let a : ℝ := -q.re
  have ha : 0 < a := neg_pos.mpr hb'.1
  have had : a + 1 ≠ 0 := by positivity
  let A : ℝ := a / (a + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : A < 1 := by
    dsimp [A]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hm : A • circleReference ∈ circleParameterDomain := by
    change (A • circleReference).re < 0 ∧ ‖A • circleReference‖ < 1 / 6
    constructor
    · simpa [circleReference, Complex.real_smul] using (mul_neg_of_pos_of_neg hA
        (by norm_num : (-1 / 12 : ℝ) < 0))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA]
      have hr : ‖circleReference‖ = (1 / 12 : ℝ) := by
        norm_num [circleReference]
      rw [hr]
      nlinarith
  have hq : q = -(a : ℂ) := by
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.ofReal_re]
      dsimp [a]
      ring
    · simpa only [Complex.neg_im, Complex.ofReal_im, neg_zero] using hb'.2
  have href := circle_cubic_parameter_ne_zero circleReference_mem t
  have hf : nativeCubic u 0 = q * nativeCubic u circleReference := by
    dsimp only [q, circleFiberRatio, u]
    exact (div_mul_cancel₀ _ href).symm
  apply circle_cubic_parameter_ne_zero hm t
  have he : nativeCubic u (A • circleReference) =
      (A : ℂ) * nativeCubic u circleReference +
        (1 / ((a : ℂ) + 1)) * nativeCubic u 0 := by
    dsimp only [nativeCubic, A, Complex.real_smul]
    push_cast
    have hadC : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast had
    field_simp [hadC]
    ring
  change nativeCubic u (A • circleReference) = 0
  rw [he, hf, hq]
  dsimp only [A]
  push_cast
  have hadC : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast had
  field_simp [hadC]
  ring

lemma circleLiftRoot_zero_parameter_continuous (t : ℝ) :
    ContinuousAt (fun s : ℂ => circleLiftRoot s (t : ℂ)) 0 := by
  have hr : ContinuousAt (fun s : ℂ => circleFiberRatio s (t : ℂ)) 0 := by
    unfold circleFiberRatio nativeCubic
    fun_prop
  exact continuousAt_const.mul ((Complex.continuousAt_sqrt
    (circleFiberRatio_zero_regular t)).comp (f := fun s : ℂ =>
      circleFiberRatio s (t : ℂ)) hr)

lemma circleLiftRoot_zero_real_continuous :
    Continuous (fun t : ℝ => circleLiftRoot 0 (t : ℂ)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hr : ContinuousAt (fun x : ℝ => circleFiberRatio 0 (x : ℂ)) t := by
    unfold circleFiberRatio nativeCubic
    exact (((circleCoordinate_real_continuous.continuousAt.pow 3).div_const 3).add
      (circleCoordinate_real_continuous.continuousAt.pow 2) |>.add continuousAt_const).div
      ((((circleCoordinate_real_continuous.continuousAt.pow 3).div_const 3).add
        (circleCoordinate_real_continuous.continuousAt.pow 2)).add continuousAt_const)
      (circle_cubic_parameter_ne_zero circleReference_mem t)
  have hh := (circleReferenceRoot_real_analytic t).continuousAt.comp
    Complex.continuous_ofReal.continuousAt
  exact hh.mul ((Complex.continuousAt_sqrt (circleFiberRatio_zero_regular t)).comp
    (f := fun x : ℝ => circleFiberRatio 0 (x : ℂ)) hr)

lemma circleCoordinate_norm_le_four (t : ℝ) : ‖circleCoordinate (t : ℂ)‖ ≤ 4 := by
  calc
    ‖circleCoordinate (t : ℂ)‖ ≤ ‖(-2 : ℂ)‖ + ‖2 * circlePhase (t : ℂ)‖ :=
      norm_sub_le _ _
    _ = 4 := by rw [norm_mul, circlePhase_real_norm]; norm_num

lemma circleLiftRoot_norm_le_seven {s : ℂ} (hs : ‖s‖ ≤ 1) (t : ℝ) :
    ‖circleLiftRoot s (t : ℂ)‖ ≤ 7 := by
  have hu := circleCoordinate_norm_le_four t
  have hsquare := congrArg (fun z : ℂ => ‖z‖) (circleLiftRoot_square s t)
  rw [norm_pow] at hsquare
  have hF : ‖nativeCubic (circleCoordinate (t : ℂ)) s‖ ≤
      ‖circleCoordinate (t : ℂ)‖ ^ 3 / 3 +
        ‖circleCoordinate (t : ℂ)‖ ^ 2 + ‖s‖ := by
    unfold nativeCubic
    grw [norm_add_le, norm_add_le, norm_div, norm_pow, norm_pow]
    norm_num
  have h3 : ‖circleCoordinate (t : ℂ)‖ ^ 3 ≤ (4 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hu 3
  have h2 : ‖circleCoordinate (t : ℂ)‖ ^ 2 ≤ (4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu 2
  nlinarith [norm_nonneg (circleLiftRoot s (t : ℂ))]

lemma circleVelocity_norm (t : ℝ) : ‖circleVelocity (t : ℂ)‖ = 4 * Real.pi := by
  simp only [circleVelocity, norm_mul, circlePhase_real_norm, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num

lemma circlePeriod_integrand_bound {s : ℂ} (hs : ‖s‖ ≤ 1) (t : ℝ) :
    ‖circleLiftRoot s (t : ℂ) * circleVelocity (t : ℂ)‖ ≤ 28 * Real.pi := by
  rw [norm_mul, circleVelocity_norm]
  exact (mul_le_mul_of_nonneg_right (circleLiftRoot_norm_le_seven hs t)
    (by positivity)).trans_eq (by ring)

end WP.Analysis.PainleveNativeCircle
