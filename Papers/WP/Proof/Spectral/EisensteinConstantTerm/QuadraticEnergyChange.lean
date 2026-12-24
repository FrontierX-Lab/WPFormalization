import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalEnergyJumpDensity
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The change from Laplacian energy to the literal critical-line
parameter has Jacobian (2r) on the positive half-line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- Energy of the original critical parameter (1/2+ir). -/
def criticalSpectralEnergy (r : ℝ) : ℝ := 1/4+r^2

theorem critical_spectral_energy_image :
    criticalSpectralEnergy '' Ioi (0:ℝ) = Ioi (1/4:ℝ) := by
  apply Subset.antisymm
  · rintro _ ⟨r,hr,rfl⟩
    change 1/4 < 1/4+r^2
    linarith only [sq_pos_of_pos (show 0<r from hr)]
  · intro x hx
    refine ⟨Real.sqrt (x-1/4),Real.sqrt_pos.mpr (sub_pos.mpr hx),?_⟩
    change 1/4+(Real.sqrt (x-1/4))^2=x
    rw [Real.sq_sqrt (sub_nonneg.mpr hx.le)]
    ring

theorem critical_spectral_energy_injOn : InjOn criticalSpectralEnergy (Ioi (0:ℝ)) := by
  intro r hr s hs he
  apply (sq_eq_sq₀ hr.le hs.le).mp
  change 1/4+r^2=1/4+s^2 at he
  linarith only [he]

theorem critical_parameter_of_spectral_energy {r : ℝ} (hr : 0<r) :
    criticalEnergyParameter (criticalSpectralEnergy r)=(1/2:ℂ)+(r:ℂ)*Complex.I := by
  have hx : 1/4<criticalSpectralEnergy r := by
    change 1/4<1/4+r^2
    linarith only [sq_pos_of_pos hr]
  rw [critical_energy_parameter_formula hx,show criticalSpectralEnergy r-1/4=r^2 by
    unfold criticalSpectralEnergy; ring,Real.sqrt_sq hr.le]

/-- Exact positive-parameter change of variables for every nonnegative
spectral weight. -/
theorem critical_spectral_energy_lintegral (H : ℝ→ℝ≥0∞) :
    (∫⁻ x in Ioi (1/4:ℝ), H x) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (2*r)*H (criticalSpectralEnergy r) := by
  have hD (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt criticalSpectralEnergy (2*r) (Ioi (0:ℝ)) r := by
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt (fun x : ℝ => 1/4+x^2) (2*r) r
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using
      (hasDerivAt_pow 2 r).const_add (1/4:ℝ)
  rw [←critical_spectral_energy_image,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hD critical_spectral_energy_injOn]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change ENNReal.ofReal |2*r| * H (criticalSpectralEnergy r)=_
  rw [abs_of_pos (mul_pos (by norm_num) (show 0<r from hr))]

/-- The two critical reflections of a genuine diagonal resolvent jump
have the same scalar mass. -/
theorem critical_reflected_jump_mass_eq (F : ℂ→ℂ) (s : ℂ) (hIm : s.im≠0)
    (q₁ q₂ : ℝ)
    (h₁ : F s-F (1-s)=(2*s-1)⁻¹*(q₁:ℂ))
    (h₂ : F (1-s)-F (1-(1-s))=(2*(1-s)-1)⁻¹*(q₂:ℂ)) :
    q₁=q₂ := by
  rw [sub_sub_cancel,show 2*(1-s)-1=-(2*s-1) by ring,inv_neg,neg_mul] at h₂
  have hA : F s-F (1-s)=(2*s-1)⁻¹*(q₂:ℂ) := by
    have h := congrArg Neg.neg h₂
    simpa only [neg_sub,neg_neg] using h
  have hNZ : 2*s-1≠0 := by
    intro h
    have hz := congrArg Complex.im h
    have hI : 2*s.im=0 := by
      simpa [Complex.sub_im,Complex.mul_im] using hz
    exact hIm ((mul_eq_zero.mp hI).resolve_left (by norm_num))
  exact Complex.ofReal_injective ((mul_left_cancel₀ (inv_ne_zero hNZ)) (h₁.symm.trans hA))

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
