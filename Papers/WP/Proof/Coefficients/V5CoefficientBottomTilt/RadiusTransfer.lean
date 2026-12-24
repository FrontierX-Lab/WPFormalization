import Papers.WP.Proof.Coefficients.V5CoefficientBottomTilt.Displacement
import Papers.WP.Proof.Coefficients.UniformSaddleReduction

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.BottomTilt
open Set Filter WP.Coefficients
open scoped Topology

lemma actual_radius_transfer : ∃ B : ℝ,0<B ∧ ∀ h m : ℕ,0<h →
    ∀ z : ℝ,0<z → z≤r 0 → (m:ℝ)=(h:ℝ)*unscaledMean z →
      tiltedKernelMass z h m*Real.exp (-((h:ℝ)*B*(3/2-unscaledMean z)^2))≤
        tiltedKernelMass (r 0) h m := by
  obtain ⟨B,hB,hdef⟩ := unscaled_logarithmic_legendre_defect_bound
  refine ⟨B,hB,?_⟩
  intro h m hh z hz hzr hm
  have hr := r_pos 0 ⟨le_rfl,y₀_pos⟩
  have hzpos := tiltedKernelMass_pos z hz hzr h m hh
  have hrpos := tiltedKernelMass_pos (r 0) hr le_rfl h m hh
  have hhR : 0≤(h:ℝ) := Nat.cast_nonneg _
  have he : Real.log (tiltedKernelMass (r 0) h m)=Real.log (tiltedKernelMass z h m)-
      (h:ℝ)*(unscaledLogPotential (r 0)-unscaledLogPotential z-
        unscaledMean z*(Real.log (r 0)-Real.log z)) := by
    rw [tiltedKernelMass_log_identity (r 0) hr le_rfl h m hh,
      tiltedKernelMass_log_identity z hz hzr h m hh]
    unfold unscaledLogPotential
    rw [hm]
    ring
  have hlow : Real.log (tiltedKernelMass z h m)-(h:ℝ)*B*(3/2-unscaledMean z)^2≤
      Real.log (tiltedKernelMass (r 0) h m) := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left (hdef z ⟨hz.le,hzr⟩) hhR]
  have hexp := Real.exp_le_exp.mpr hlow
  simpa only [sub_eq_add_neg,Real.exp_add,Real.exp_log hzpos,Real.exp_log hrpos] using hexp

end WP.V5.CoefficientsVolume.BottomTilt
