import Papers.WP.Proof.Volumes.ExtractionAmplitude
import Papers.WP.Proof.Volumes.ExtractionPhaseEuler
import Papers.WP.Proof.Analysis.ThetaDifferential

/-! Exact differentiation of the original normalized extraction amplitude,
using only the physical kernel derivative and inverse parameter identities. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

lemma log_extractionB_hasDerivAt_parameter (p : ℕ) (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) y₀) :
    HasDerivAt (fun x => Real.log (extractionB p x))
      (transportBeta p Y / (A Y*r Y) * (a Y)⁻¹) (XR Y) := by
  let f : ℝ → ℝ := fun u => (1/2 : ℝ)*Real.log (A u*Theta u)+((p : ℝ)/2)*Real.log (r u)
  have hYc : Y ∈ Icc (0 : ℝ) y₀ := ⟨hY.1.le, hY.2.le⟩
  have hInv : inverseY (XR Y) = Y := Analysis.inverseY_eq_of_root _ _ hY.2.le rfl
  have hf : HasDerivAt f (transportBeta p Y / (A Y*r Y)) Y := by
    simpa only [f, transportBeta, Theta, moment₁] using
      Analysis.transportPrimitive_hasDerivAt_open_parameter p Y hY
  have hfi : HasDerivAt f (transportBeta p Y / (A Y*r Y)) (inverseY (XR Y)) := by
    simpa only [hInv] using hf
  have hd := (hfi.comp (XR Y) (Analysis.inverseY_analytic_hasDerivAt_of_lt Y hY.2).2).sub_const (f 0)
  have ht : Tendsto inverseY (𝓝 (XR Y)) (𝓝 Y) := by
    simpa only [hInv] using (Analysis.inverseY_analytic_hasDerivAt_of_lt Y hY.2).1.continuousAt.tendsto
  have hzero : (0 : ℝ) ∈ Ico (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos⟩
  have hr0 := r_pos 0 hzero
  have hb0 := mul_pos (Analysis.marked_A_pos 0 ⟨le_rfl, y₀_pos.le⟩)
    (Analysis.marked_Theta_pos 0 ⟨le_rfl, y₀_pos.le⟩)
  have he : (fun x => Real.log (extractionB p x)) =ᶠ[𝓝 (XR Y)] (fun x => f (inverseY x)-f 0) := by
    filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hY)] with x hx
    have hxc : inverseY x ∈ Icc (0 : ℝ) y₀ := ⟨hx.1.le, hx.2.le⟩
    have hr := r_pos (inverseY x) ⟨hx.1.le, hx.2⟩
    have hb := mul_pos (Analysis.marked_A_pos (inverseY x) hxc)
      (Analysis.marked_Theta_pos (inverseY x) hxc)
    have hExp := Analysis.positive_amplitude_ratio_log (r (inverseY x)) (r 0)
      (A (inverseY x)*Theta (inverseY x)) (A 0*Theta 0) ((p : ℝ)/2) hr hr0 hb hb0
    change Real.exp (((p : ℝ)/2)*Real.log (r (inverseY x)/r 0)+
      (1/2 : ℝ)*Real.log ((A (inverseY x)*Theta (inverseY x))/(A 0*Theta 0))) = extractionB p x at hExp
    rw [←hExp, Real.log_exp, Real.log_div hr.ne' hr0.ne', Real.log_div hb.ne' hb0.ne']
    dsimp only [f]
    ring
  exact hd.congr_of_eventuallyEq he

end WP.HigherOrder.V5
