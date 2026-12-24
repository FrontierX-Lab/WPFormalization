import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeCircularMinimumSelector
import Mathlib.Probability.Moments.Variance

/-! The centered bridge increment variance depends only on the actual circular separation. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev A := actualBCMarkedProjectionVariance (1, 0)
private def X (t : ArityTime) (B : WienerPath) := actualMarkedBridgeCenteredWiener B t

private theorem abs_small_representative (x : ℝ) (hx : |x| ≤ 1) :
    |x| * (1 - |x|) = ‖(x : Circle)‖ * (1 - ‖(x : Circle)‖) := by
  have hn {x : ℝ} (h : |x| ≤ 1 / 2) : ‖(x : Circle)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using h)
  by_cases h : |x| ≤ 1 / 2
  · rw [hn h]
  · have h' : 1 / 2 < |x| := lt_of_not_ge h
    rcases le_or_gt 0 x with hp | hp
    · rw [abs_of_nonneg hp] at h' hx ⊢
      have hb : |x - 1| = 1 - x := by rw [abs_of_nonpos (sub_nonpos.mpr hx)]; ring
      have hC : ((x - 1 : ℝ) : Circle) = (x : Circle) := by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      have hg := hn (x := x - 1) (by rw [hb]; linarith)
      rw [hC, hb] at hg
      rw [hg]
      ring
    · rw [abs_of_neg hp] at h' hx ⊢
      have hb : |x + 1| = x + 1 := abs_of_nonneg (by linarith)
      have hg := hn (x := x + 1) (by rw [hb]; linarith)
      rw [AddCircle.coe_add_period, hb] at hg
      rw [hg]
      ring

private theorem eval_covariance (s t : ArityTime) :
    cov[X s, X t; W] = A * (min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) := by
  change cov[fun B => actualMarkedBridgeCenteredWiener B s,
    fun B => actualMarkedBridgeCenteredWiener B t; W] = _
  simpa only [actualMarkedBridgeWiener, ContinuousMap.coe_mk, mul_zero, add_zero] using
    actualMarkedBridgeWiener_covariance 0 s t

private theorem eval_memLp (s : ArityTime) : MemLp (X s) 2 W :=
  (actualMarkedBridgeCenteredWiener_isGaussianProcess.hasGaussianLaw_eval s).memLp_two

/-- The actual scalar bridge increment variance is the original variance coefficient times
the invariant circle distance multiplied by its complementary arc fraction. -/
theorem actualCenteredArityBridge_increment_variance (s t : ArityTime) :
    Var[fun B => actualMarkedBridgeCenteredWiener B s - actualMarkedBridgeCenteredWiener B t; W] =
      let δ := dist ((s : ℝ) : Circle) ((t : ℝ) : Circle)
      A * (δ * (1 - δ)) := by
  dsimp only
  change Var[X s - X t; W] = _
  have hS : AEMeasurable (X s) W := (eval_memLp s).aemeasurable
  have hT : AEMeasurable (X t) W := (eval_memLp t).aemeasurable
  rw [variance_sub (eval_memLp s) (eval_memLp t), ← covariance_self hS,
    ← covariance_self hT, eval_covariance, eval_covariance, eval_covariance]
  have hDiff : |(s : ℝ) - (t : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← abs_small_representative _ hDiff]
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [min_self, min_self, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_self, min_self, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end WP.V5.Brownian.BC.OrdinaryOffspring
