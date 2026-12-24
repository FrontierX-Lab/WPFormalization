import Papers.WP.Proof.Analysis.Painleve.GIKM.BorelConnectionTrace

/-! The explicit forcing contributes exactly 49*pi/625 at the first
singularity. The remaining actual nonlinear trace is proved to converge;
its numerical evaluation remains a separate open connection problem. -/
noncomputable section
namespace WP.Analysis.PainleveConnectionValue
open Complex Set Filter MeasureTheory PainleveBorel PainleveCCHActual
open scoped Topology

def borelNonlinearAngular (θ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * segmentConvolution slitBorelH (deriv slitBorelH) (Real.sin θ : ℂ)

def borelNonlinearTrace (b : ℝ) : ℂ := ∫ θ : ℝ in 0..b, borelNonlinearAngular θ

def borelElementaryTrace (b : ℝ) : ℂ :=
  (588 / 1875 : ℂ) * (((b - Real.sin b * Real.cos b) / 2 : ℝ) : ℂ)

lemma borelNonlinearAngular_continuousAt {θ : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ < Real.pi / 2) :
    ContinuousAt borelNonlinearAngular θ := by
  have he : borelNonlinearAngular = fun θ : ℝ =>
      borelTrigForcing θ - (588 / 1875 : ℂ) * (Real.sin θ : ℂ) ^ 2 := by
    funext u
    unfold borelNonlinearAngular borelTrigForcing
    ring
  rw [he]
  exact (borelTrigForcing_continuousAt hlo hhi).sub (by fun_prop)

lemma borelElementaryTrace_integral (b : ℝ) :
    (∫ θ : ℝ in 0..b, (588 / 1875 : ℂ) * (Real.sin θ : ℂ) ^ 2) =
      borelElementaryTrace b := by
  rw [intervalIntegral.integral_const_mul]
  have hs : (fun θ : ℝ => (Real.sin θ : ℂ) ^ 2) =
      (fun θ : ℝ => ((Real.sin θ ^ 2 : ℝ) : ℂ)) := by
    funext u
    push_cast
    rfl
  rw [hs, intervalIntegral.integral_ofReal, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, zero_mul, sub_zero, zero_sub]
  unfold borelElementaryTrace
  congr 2
  ring

/-- This exact decomposition exposes the genuinely nonlinear contribution;
it does not set that contribution to a guessed numerical value. -/
theorem borelNonlinearTrace_eq {b : ℝ} (hb : 0 ≤ b) (hbp : b < Real.pi / 2) :
    borelNonlinearTrace b = borelForcingTrace b - borelElementaryTrace b := by
  have hE : IntervalIntegrable (fun θ : ℝ =>
      (588 / 1875 : ℂ) * (Real.sin θ : ℂ) ^ 2) volume 0 b :=
    (by fun_prop : Continuous (fun θ : ℝ => (588 / 1875 : ℂ) *
      (Real.sin θ : ℂ) ^ 2)).intervalIntegrable _ _
  have hN : IntervalIntegrable borelNonlinearAngular volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    intro θ hθ
    exact (borelNonlinearAngular_continuousAt (by linarith [hθ.1, Real.pi_pos])
      (hθ.2.trans_lt hbp)).continuousWithinAt
  have he := intervalIntegral.integral_add hE hN
  change (∫ θ : ℝ in 0..b, (588 / 1875 : ℂ) * (Real.sin θ : ℂ) ^ 2 +
    borelNonlinearAngular θ) = _ at he
  rw [borelElementaryTrace_integral] at he
  change borelForcingTrace b = borelElementaryTrace b + borelNonlinearTrace b at he
  linear_combination -he

lemma borelElementaryTrace_limit :
    Tendsto borelElementaryTrace (𝓝[<] (Real.pi / 2)) (𝓝 ((49 * Real.pi / 625 : ℝ) : ℂ)) := by
  have hc : Continuous borelElementaryTrace := by unfold borelElementaryTrace; fun_prop
  have he : borelElementaryTrace (Real.pi / 2) = ((49 * Real.pi / 625 : ℝ) : ℂ) := by
    unfold borelElementaryTrace
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_zero]
    push_cast
    ring
  rw [← he]
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Actual unconditional nonlinear trace limit. Only the remaining evaluation
of this trace can turn the symbolic local coefficient into a numerical one. -/
theorem borelNonlinearTrace_limit :
    Tendsto borelNonlinearTrace (𝓝[<] (Real.pi / 2))
      (𝓝 (-((Real.sqrt 2 : ℂ) * actualCCHLocalS) - ((49 * Real.pi / 625 : ℝ) : ℂ))) := by
  apply (borelForcingTrace_limit.sub borelElementaryTrace_limit).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by positivity)] with b hb
  exact (borelNonlinearTrace_eq hb.1.le hb.2).symm

/-- A precise numerical reduction, not a numerical evaluation: the right
side is still OPEN. No extra trace hypothesis is supplied to any actual
GIKM producer, and neither side is claimed proved by this equivalence. -/
theorem numeric_connection_iff_trace_evaluation :
    actualCCHLocalS = -((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ) ↔
      Tendsto borelNonlinearTrace (𝓝[<] (Real.pi / 2))
        (𝓝 (((Real.sqrt (3 / 5) / Real.pi - 49 * Real.pi / 625 : ℝ) : ℂ))) := by
  have hroot : Real.sqrt 2 * Real.sqrt (6 / 5) = 2 * Real.sqrt (3 / 5) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (6 / 5) = 4 * (3 / 5) by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hr : Real.sqrt 2 * (Real.sqrt (6 / 5) / (2 * Real.pi)) =
      Real.sqrt (3 / 5) / Real.pi := by
    field_simp
    linear_combination hroot
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hc : (Real.sqrt 2 : ℂ) * ((Real.sqrt (6 / 5) / (2 * Real.pi) : ℝ) : ℂ) =
      ((Real.sqrt (3 / 5) / Real.pi : ℝ) : ℂ) := by exact_mod_cast hr
  constructor
  · intro he
    have hl := borelNonlinearTrace_limit
    rw [he, mul_neg, neg_neg, hc] at hl
    simpa only [Complex.ofReal_sub] using hl
  · intro hl
    have he := tendsto_nhds_unique borelNonlinearTrace_limit hl
    apply mul_left_cancel₀ hs
    rw [mul_neg]
    push_cast at he hc ⊢
    linear_combination -he + hc

end WP.Analysis.PainleveConnectionValue
