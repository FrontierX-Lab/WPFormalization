import Papers.WP.Proof.Analysis.KernelAction
import Papers.WP.Proof.Analysis.ParameterInverse
/-! All exact action/kernel/density identifications on the original
half-open physical parameter interval, including its origin. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsDensityProof
open Set

theorem action_density_identifications_proved (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    (H Y (r Y)).re = 3*action Y/(2*Real.rpow (Delta Y) (3/2:ℝ)) ∧
      A Y*a Y*r Y = action Y/Real.sqrt (Delta Y) ∧
      Psi (XR Y) = density Y/2 := by
  have hD := Delta_pos Y hY
  have hS := Real.sqrt_pos.mpr hD
  have hr := (stationary_root_proof Y hY).2.2.2
  have hI := action_integral_kernel Y (T Y) (hY.2.trans (stationary_root_proof Y hY).1.1)
  change action Y=(2/3:ℝ)*Delta Y*Real.sqrt (Delta Y)*
    (H Y ((2*Delta Y:ℝ):ℂ)).re at hI
  rw [←hr] at hI
  have hpow : Real.rpow (Delta Y) (3/2:ℝ) = Delta Y*Real.sqrt (Delta Y) := by
    rw [Real.rpow_eq_pow,show (3/2:ℝ)=1+(1/2:ℝ) by ring,
      Real.rpow_add hD,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hA : A Y*a Y = (H Y (r Y)).re/3 := by
    rw [A,barH,ite_eq_right (ne_of_lt hY.2),mul_one,Complex.div_ofReal_re]
    field_simp [(a_pos Y hY).ne']
  refine ⟨?_,?_,?_⟩
  · rw [hI,hpow]
    field_simp [hD.ne',hS.ne']
  · rw [hA,hr,hI]
    field_simp [hS.ne']
    rw [hr]
  · rw [Psi,Analysis.inverseY_eq_of_root (XR Y) Y hY.2.le rfl]

end WP.V5.FoundationsDensityProof
