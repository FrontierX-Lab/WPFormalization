import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeLinearLimit
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Remove the finite endpoint drift from the characteristic limit, using the
actual probability on the odd paths. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open Filter MeasureTheory
open scoped Topology unitInterval

variable {k : ℕ} (t : Fin k → I) (c : Fin k → ℝ)

theorem odd_path_char (m : ℕ) :
    (∫ x, Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)
      ∂((uniform m).map (fun w => w.rootedPath.1)).toMeasure) =
      projectionChar (coeff t c m) * phase 1 (-(ratio m * ∑ i, c i * (t i).val)) := by
  let : MeasurableSpace (OddBridge m) := ⊤
  let : MeasurableSingletonClass (OddBridge m) := ⟨fun _ => trivial⟩
  let p (w : OddBridge m) := w.rootedPath.1
  have hp : Measurable p := measurable_of_countable _
  have hc : Continuous (fun x : C(I, ℝ) =>
      Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)) := by fun_prop
  rw [← PMF.toMeasure_map p (uniform m) hp,
    integral_map hp.aemeasurable hc.measurable.aestronglyMeasurable, PMF.integral_eq_sum,
    projectionChar, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [div_mul_eq_mul_div, phase, phase, ← Complex.exp_add, coeff_projection]
  have h :
      ((↑(1 * ((∑ i, c i * w.rootedPath.1 (t i)) + ratio m * ∑ i, c i * (t i).val)) : ℂ) *
          Complex.I +
        (↑(1 * -(ratio m * ∑ i, c i * (t i).val)) : ℂ) * Complex.I) =
      ((∑ i, c i * p w (t i) : ℝ) : ℂ) * Complex.I := by
    simp only [p, one_mul, ← add_mul, ← Complex.ofReal_add, add_neg_cancel_right]
  rw [h]
  simp only [uniform, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv]
  rw [mul_comm]

theorem odd_path_char_limit (k : ℕ) (t : Fin k → I) (c : Fin k → ℝ) :
    Tendsto (fun m => ∫ x, Complex.exp (((∑ i, c i * x (t i) : ℝ) : ℂ) * Complex.I)
      ∂((uniform m).map (fun w => w.rootedPath.1)).toMeasure) atTop
      (𝓝 (Complex.exp ((-bridgeVariance t c / 2 : ℝ) : ℂ))) := by
  have h : Tendsto (fun m => phase 1 (-(ratio m * ∑ i, c i * (t i).val))) atTop (𝓝 1) := by
    have hc : Continuous (fun r => phase 1 (-(r * ∑ i, c i * (t i).val))) := by
      unfold phase
      fun_prop
    simpa only [Function.comp_def, zero_mul, neg_zero, one_mul, phase, Complex.ofReal_zero,
      Complex.exp_zero] using ((hc.tendsto 0).comp tendsto_ratio)
  simp_rw [odd_path_char]
  simpa only [mul_one] using ((coeff_char_limit t c).mul h)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
