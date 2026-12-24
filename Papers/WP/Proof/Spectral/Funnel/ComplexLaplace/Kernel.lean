import Papers.WP.Proof.Spectral.Funnel.IntegratedAnalytic.Dominated
import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.Cutoff

/-! The actual absolute-length complex Laplace kernel. The generic measure
calculus is consumed below by the original compact Riesz representation;
no Laplace law is assumed in the actual source conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ComplexLaplace
open MeasureTheory Set Complex ModelZeta FunnelLaplace IntegratedAnalytic

def kernel (z : ℂ) (u : ℝ) : ℂ := Complex.exp (-((z - 1 / 2) * ((|u| : ℝ) : ℂ)))

def measureTransform (mu : Measure ℝ) (z : ℂ) : ℂ := ∫ u, kernel z u ∂mu

lemma kernel_norm (z : ℂ) (u : ℝ) : ‖kernel z u‖ = realLaplace z.re u := by
  unfold kernel realLaplace
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

lemma kernel_norm_le {a : ℝ} {z : ℂ} (ha : a ≤ z.re) (u : ℝ) :
    ‖kernel z u‖ ≤ realLaplace a u := by
  rw [kernel_norm]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (abs_nonneg u)]

lemma kernel_real (a u : ℝ) : kernel (a : ℂ) u = (realLaplace a u : ℂ) := by
  unfold kernel realLaplace
  push_cast
  congr 1
  ring

lemma measure_transform_integrable (mu : Measure ℝ)
    (hm : ∀ a : ℝ, 1 < a → Integrable (realLaplace a) mu)
    (z : ℂ) (hz : 1 < z.re) : Integrable (kernel z) mu := by
  apply (hm z.re hz).mono' (show AEStronglyMeasurable (kernel z) mu from
    (show Continuous (kernel z) by unfold kernel; fun_prop).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun u => (kernel_norm z u).le)

lemma measure_transform_analytic (mu : Measure ℝ)
    (hm : ∀ a : ℝ, 1 < a → Integrable (realLaplace a) mu) :
    AnalyticOnNhd ℂ (measureTransform mu) (rightHalfPlane 1) := by
  apply analytic_integral_of_halfplane_majorant mu kernel
  · intro z
    exact (show Continuous (kernel z) by unfold kernel; fun_prop).aestronglyMeasurable
  · intro u z _hz
    unfold kernel
    fun_prop
  · intro a ha
    exact ⟨realLaplace a, hm a ha, fun u z hz => kernel_norm_le hz u⟩

end WP.V5.Spectral.ComplexLaplace
