import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Papers.WP.Proof.Geometry.ActualCuspEuclideanArea.Derivative
import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.ParabolicCoordinate

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane MatrixGroups

def qComplex (P : SL(2,ℝ)) (z : ℂ) : ℂ := expDisk (mobiusComplex P⁻¹ z)
def phaseQComplex (P : SL(2,ℝ)) (c : ℂ) (z : ℂ) : ℂ := qComplex P z*c

lemma qComplex_upstairs (P : SL(2,ℝ)) (z : ℍ) : qComplex P (z:ℂ) = upstairsCuspQ P 1 z := by
  simp only [qComplex,expDisk,mobiusComplex,UpperHalfPlane.ofComplex_apply,upstairsCuspQ,abs_one]

lemma phaseQComplex_hasDerivAt (P : SL(2,ℝ)) (c : ℂ) (z : ℍ) :
    HasDerivAt (phaseQComplex P c)
      (((2*(Real.pi:ℂ)*Complex.I)*qComplex P (z:ℂ))*deriv (mobiusComplex P⁻¹) (z:ℂ)*c) (z:ℂ) := by
  have hm : DifferentiableAt ℂ (mobiusComplex P⁻¹) (z:ℂ) :=
    (UpperHalfPlane.analyticAt_smul (g:=Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) z).differentiableAt
  exact ((expDisk_hasDerivAt _).comp (z:ℂ) hm.hasDerivAt).mul_const c

/-- The ACTUAL positive q-coordinate derivative includes the entire
Moebius frame derivative. Both physical Jacobians remain explicit. -/
lemma phaseQComplex_derivative_norm_sq (P : SL(2,ℝ)) (c : ℂ) (hc : ‖c‖ = 1) (z : ℍ) :
    ‖deriv (phaseQComplex P c) (z:ℂ)‖^2 =
      ((2*Real.pi)^2*‖qComplex P (z:ℂ)*c‖^2)*‖deriv (mobiusComplex P⁻¹) (z:ℂ)‖^2 := by
  rw [(phaseQComplex_hasDerivAt P c z).deriv]
  simp only [norm_mul,hc,mul_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_I]
  ring
end WP.V5.Spectral.FilledWeightCocycle
