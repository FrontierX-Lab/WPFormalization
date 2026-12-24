import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkCovariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeExcursion
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Average the conditional characteristic estimate over the actual uniform
ordered trees. There is no tilt by degree or by the time of the minimum. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

private def avg {A : Type} [Fintype A] (f : A → ℂ) : ℂ := (∑ x, f x) / Fintype.card A

private theorem avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℂ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [mul_comm, div_mul_eq_div_div]

private theorem avg_bound {A : Type} [Fintype A] [Nonempty A] {f g : A → ℂ} {b : ℝ}
    (h : ∀ i, ‖f i - g i‖ ≤ b) : ‖avg f - avg g‖ ≤ b := by
  rw [avg, avg, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  apply ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem integral_avg {A : Type} [Fintype A] [Nonempty A]
    (r : A → C(I, ℝ)) (g : C(I, ℝ) → ℂ) (hg : Continuous g) :
    (∫ x, g x ∂((PMF.uniformOfFintype A).map r).toMeasure) = avg (fun a => g (r a)) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hr := measurable_of_countable r
  rw [← PMF.toMeasure_map _ _ hr, integral_map hr.aemeasurable hg.measurable.aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [avg, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
    div_eq_inv_mul]

variable {k m : ℕ} (t : Fin k → I) (c : Fin k → ℝ)

def linearTest (x : C(I, ℝ)) : ℂ :=
  Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)

theorem continuous_linearTest : Continuous (linearTest t c) := by unfold linearTest; fun_prop

private theorem mark_error (hm : 0 < m) (q : PlaneShape m) (f : Fin m → Fin 3) :
    |(∑ i, c i * planeLabelPath hm (scale m) (q, f) (t i)) -
      ∑ r, markWeights t c q r * ((f r).val - 1 : ℝ)| ≤ markBound c m := by
  have he : (∑ r, markWeights t c q r * ((f r).val - 1 : ℝ)) =
      ∑ i, c i * (scale m * ∑ r, coeffs q (slot m (t i)) r * ((f r).val - 1 : ℝ)) := by
    simp only [markWeights, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  rw [he, ← Finset.sum_sub_distrib, markBound, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum ?_
  intro i _
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (mark_floor_error hm q f (t i)) (abs_nonneg _)).trans
    (mul_comm _ _).le

private theorem char_diff {x y b : ℝ} (h : |x - y| ≤ b) (hb : b ≤ 1) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ 2 * b := by
  have he : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      (Complex.exp (↑(x - y) * Complex.I) - 1) * Complex.exp (y * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub, ← add_mul,
      sub_add_cancel]
  have hz : ‖(↑(x - y) * Complex.I)‖ ≤ b := by
    rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (Complex.norm_exp_sub_one_le (hz.trans hb)).trans
    (mul_le_mul_of_nonneg_left hz (by norm_num))

private theorem avg_label (hm : 0 < m) (q : PlaneShape m) (hb : markBound c m ≤ 1) :
    ‖avg (fun f => linearTest t c (planeLabelPath hm (scale m) (q, f))) -
      markChar (markWeights t c q)‖ ≤ 2 * markBound c m := by
  apply avg_bound
  intro f
  exact char_diff (mark_error t c hm q f) hb

private instance inhabitedShape (m : ℕ) : Nonempty (PlaneShape m) :=
  ⟨(uniformPlaneLabelledTree m).support_nonempty.choose.1⟩

def totalBound (m : ℕ) := 2 * markBound c m + (markBound c m ^ 2 + covarianceBound c m)

/-- Error between the continuous-label Fourier test and the bounded covariance
test of the centered Dyck shape on the same actual uniform input. -/
theorem linearTest_error (n : ℕ) (hb : markBound c (n + 1) ≤ 1) :
    ‖(∫ x, linearTest t c x ∂(planeLabelPathLaw (scale (n + 1)) n : Measure C(I, ℝ))) -
      ∫ x, gaussianTest t c x ∂(centeredShapeLaw (n + 1) : Measure C(I, ℝ))‖ ≤
      totalBound c (n + 1) := by
  change ‖(∫ x, linearTest t c x ∂((PMF.uniformOfFintype (PlaneLabelledTree (n + 1))).map
      (planeLabelPath (Nat.succ_pos n) (scale (n + 1)))).toMeasure) -
    ∫ x, gaussianTest t c x ∂((PMF.uniformOfFintype (PlaneShape (n + 1))).map
      centeredShapePath).toMeasure‖ ≤ _
  rw [integral_avg _ _ (continuous_linearTest _ _), integral_avg _ _ (gaussianTest t c).continuous,
    avg_prod]
  apply avg_bound
  intro q
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (avg_label t c (Nat.succ_pos _) q hb)
      (markChar_gaussian t c (Nat.succ_pos _) q hb))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
