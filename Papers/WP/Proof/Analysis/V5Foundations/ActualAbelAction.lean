import Papers.WP.Proof.Analysis.KernelZeroValues
import Papers.WP.Proof.Analysis.ParameterIdentities
/-! Source Sonine normalization including t=0, and the centered stationary
action identity with its genuine positivity on the full half-open interval. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsAbelProof
open MeasureTheory Set

theorem sonine_nonnegative_proved (t : ℝ) (ht : 0 ≤ t) :
    (∫ v : ℝ in (0)..t, a v/Real.sqrt (t-v)) = Real.sin (2*Real.sqrt t) := by
  by_cases hz : t=0
  · subst t;simp
  · exact sonine_stationary_zero t (lt_of_le_of_ne ht (Ne.symm hz))

theorem action_centered_identity_proved (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    action Y = (∫ v : ℝ in Y..T Y, a v*(y₀-v)/Real.sqrt (T Y-v)) ∧ 0 < action Y := by
  have hTY := (stationary_root_proof Y hY).1
  have hYT : Y < T Y := hY.2.trans hTY.1
  have hi₁ : IntervalIntegrable (fun v => a v*Real.sqrt (T Y-v)) volume Y (T Y) := by
    apply Continuous.intervalIntegrable
    exact Analysis.a_continuous.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
  have hi₂ := (stationary_intervalIntegrable Y (T Y) hYT).const_mul (y₀-T Y)
  have hz : (∫ v : ℝ in Y..T Y, a v/Real.sqrt (T Y-v)) = 0 :=
    (stationary_root_proof Y hY).2.1
  have he : (∫ v : ℝ in Y..T Y, a v*(y₀-v)/Real.sqrt (T Y-v)) = action Y := by
    calc
      _ = ∫ v : ℝ in Y..T Y,
          (a v*Real.sqrt (T Y-v)+(y₀-T Y)*(a v/Real.sqrt (T Y-v))) := by
        apply intervalIntegral.integral_congr
        intro v hv
        have hv' : v ∈ Icc Y (T Y) := by simpa only [uIcc_of_le hYT.le] using hv
        by_cases hvT : v=T Y
        · subst v;simp
        · have hpos : 0 < T Y-v := sub_pos.mpr (lt_of_le_of_ne hv'.2 hvT)
          have hroot : Real.sqrt (T Y-v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have hsq := Real.sq_sqrt hpos.le
          field_simp [hroot]
          rw [hsq]
          ring
      _ = (∫ v : ℝ in Y..T Y, a v*Real.sqrt (T Y-v))+
          (y₀-T Y)*(∫ v : ℝ in Y..T Y, a v/Real.sqrt (T Y-v)) := by
        rw [intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_const_mul]
      _ = _ := by rw [hz,mul_zero,add_zero];rfl
  exact ⟨he.symm,action_pos Y hY⟩

end WP.V5.FoundationsAbelProof
