import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneMoment
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneTruncation

/-! Recover the literal time-one output as an Abel integral of compact limits. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

open WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact

def abelAverage (f : ℍ → ℝ) (p : ℍ) (w : ℝ) : ℝ :=
  ∫ q, integrand (Real.cosh (dist p q) + w ^ 2) * f q

theorem truncation_limit {f : ℍ → ℝ} (hf : Measurable f)
    (hr : ∀ q, f q ∈ Icc (0 : ℝ) 1) (p : ℍ) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n => fieldAverage (truncation n hw) f p) atTop (𝓝 (abelAverage f p w)) := by
  unfold fieldAverage abelAverage
  refine tendsto_integral_of_dominated_convergence
    (fun q : ℍ => Real.exp 81 * (Real.cosh (dist q p) ^ 8)⁻¹ * (1 + w ^ 2)⁻¹)
    ?_ (((area_power_tail p 8 (by decide)).const_mul _).mul_const _) ?_ ?_
  · intro n
    have h : Measurable (pointKernel (truncation n hw) p) := by
      unfold pointKernel truncation
      apply Measurable.mul
      · apply (Real.smoothTransition.contDiff (n := 1)).continuous.measurable.comp
        fun_prop
      · apply measurable_integrand.comp
        fun_prop
    exact (h.mul hf).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun q => ?_
    rw [norm_mul, Real.norm_of_nonneg (hr q).1,dist_comm q p]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr q).2).trans (truncation_bound n hw p q)
  · refine Eventually.of_forall fun q => ?_
    apply Filter.EventuallyEq.tendsto
    filter_upwards [truncation_eventually hw p q] with n hn
    exact congrArg (fun x => x * f q) hn

theorem abel_average_integrable {f : ℍ → ℝ} (hf : Measurable f)
    (hr : ∀ q, f q ∈ Icc (0 : ℝ) 1) (p : ℍ) :
    Integrable (Function.uncurry (fun q w =>
      integrand (Real.cosh (dist p q) + w ^ 2) * f q))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine (((area_power_tail p 8 (by decide)).const_mul (Real.exp 81)).mul_prod
    integrable_inv_one_add_sq.integrableOn).mono' ?_ ?_
  · have h : Measurable (fun x : ℍ × ℝ => Real.cosh (dist p x.1) + x.2 ^ 2) := by fun_prop
    exact ((measurable_integrand.comp h).mul (hf.comp measurable_fst)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    simp only [Function.uncurry,norm_mul,Real.norm_of_nonneg (hr x.1).1,dist_comm x.1 p]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr x.1).2).trans
      (integrand_bound (Real.one_le_cosh _) _)

theorem average_abel {f : ℍ → ℝ} (hf : Measurable f)
    (hr : ∀ q, f q ∈ Icc (0 : ℝ) 1) (p : ℍ) :
    average f p = mass⁻¹ * 2 * ∫ w in Ioi (0 : ℝ), abelAverage f p w := by
  unfold abelAverage
  rw [← integral_integral_swap (abel_average_integrable hf hr p), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [integral_mul_const,kernel,dist_comm q p,profile]
  ring

end WP.V5.Spectral.PlanarCutoffs.TimeOne
