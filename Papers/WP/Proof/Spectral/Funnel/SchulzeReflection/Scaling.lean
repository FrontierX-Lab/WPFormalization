import Papers.WP.Proof.Spectral.Funnel.PairNormalization.TwoParabolicNormalization
import Papers.WP.Proof.Spectral.Hecke.Definitions

/-! The actual two-parabolic family is conjugated by ONE explicit SL matrix.
No geometric assembly, uniform analytic estimate or spectral conclusion is
assumed or defined by this elementary normalization. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeReflection
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof
open WP.Geometry.HyperbolicModel.Axial.Classification
open scoped MatrixGroups

def rho (s : ℝ) : ℝ := 2 * Real.cosh (s / 4)
def lowerParameter (s : ℝ) : ℝ := rho s ^ 2 / 2
def radius (s : ℝ) : ℝ := 2 / rho s ^ 2

theorem rho_pos (s : ℝ) : 0 < rho s := by
  exact mul_pos (by norm_num) (Real.cosh_pos _)

def scaling (s : ℝ) : SL(2, ℝ) :=
  let r := Real.sqrt (2 / rho s)
  diagonalPair r r⁻¹ (mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (div_pos (by norm_num) (rho_pos s)))))

theorem scaling_conjugate_A (s : ℝ) :
    scaling s * parabolicA (rho s) * (scaling s)⁻¹ = parabolicA 2 := by
  have hp : 0 < 2 / rho s := div_pos (by norm_num) (rho_pos s)
  rw [scaling, dilation_conjugate_A _ (ne_of_gt (Real.sqrt_pos.mpr hp)), Real.sq_sqrt hp.le]
  rw [div_mul_cancel₀ _ (ne_of_gt (rho_pos s))]

theorem scaling_conjugate_B (s : ℝ) :
    scaling s * parabolicB (rho s) * (scaling s)⁻¹ = parabolicB (lowerParameter s) := by
  have hp : 0 < 2 / rho s := div_pos (by norm_num) (rho_pos s)
  rw [scaling, dilation_conjugate_B _ (ne_of_gt (Real.sqrt_pos.mpr hp)), Real.sq_sqrt hp.le]
  congr 1
  unfold lowerParameter
  field_simp

def normalizedGroup (s : ℝ) : Subgroup SL(2, ℝ) :=
  Subgroup.closure {parabolicA 2, parabolicB (lowerParameter s)}

theorem actual_group_conjugate (s : ℝ) :
    (twoParabolicSLGroup (rho s)).map (MulAut.conj (scaling s)).toMonoidHom = normalizedGroup s := by
  rw [twoParabolicSLGroup, MonoidHom.map_closure]
  change Subgroup.closure ((fun g => scaling s * g * (scaling s)⁻¹) ''
    {parabolicA (rho s), parabolicB (rho s)}) = _
  rw [Set.image_pair, scaling_conjugate_A, scaling_conjugate_B]
  rfl

theorem radius_pos (s : ℝ) : 0 < radius s := by
  exact div_pos (by norm_num) (sq_pos_of_pos (rho_pos s))

theorem lowerParameter_mul_radius (s : ℝ) : lowerParameter s * radius s = 1 := by
  unfold lowerParameter radius
  field_simp [ne_of_gt (rho_pos s)]

theorem radius_inv (s : ℝ) : (radius s)⁻¹ = lowerParameter s := by
  unfold radius lowerParameter
  field_simp

theorem rho_zero : rho 0 = 2 := by norm_num [rho]
theorem radius_zero : radius 0 = 1 / 2 := by norm_num [radius, rho_zero]
theorem lowerParameter_zero : lowerParameter 0 = 2 := by norm_num [lowerParameter, rho_zero]

theorem radius_lt_half (s : ℝ) (hs : 0 < s) : radius s < 1 / 2 := by
  have hc : 1 < Real.cosh (s / 4) := Real.one_lt_cosh.mpr (by linarith)
  have hr : 2 < rho s := by dsimp [rho]; linarith
  unfold radius
  apply (div_lt_iff₀ (sq_pos_of_pos (rho_pos s))).2
  nlinarith

theorem radius_continuous : Continuous radius := by
  unfold radius rho
  fun_prop (disch := intro s; exact pow_ne_zero 2 (ne_of_gt (mul_pos (by norm_num) (Real.cosh_pos _))))

end WP.V5.Spectral.SchulzeReflection
