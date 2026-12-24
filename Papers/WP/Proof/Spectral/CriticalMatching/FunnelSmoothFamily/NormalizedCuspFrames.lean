import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.WordMatrixSmoothness
import Papers.WP.Proof.Spectral.Hecke.Group.HeckeActionIdentities
import Papers.WP.Proof.Spectral.Funnel.PairNormalization.TwoParabolicNormalization
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FunnelSmoothFamily
open Set WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

/-- Literal smoothly varying normalized first cusp frame. -/
def firstCuspFrame (w : ℝ) : SL(2,ℝ) := diagonal (Real.log w)

/-- Literal smoothly varying second cusp frame; the original fixed inversion
is retained, without identifying it with a varying-group element. -/
def secondCuspFrame (w : ℝ) : SL(2,ℝ) := heckeInversion * firstCuspFrame w

theorem firstCuspFrame_matrix (w : ℝ) :
    (firstCuspFrame w).val=!![Real.exp (Real.log w/2),0;0,(Real.exp (Real.log w/2))⁻¹] :=
  Matrix.SpecialLinearGroup.diag2_coe' (Real.exp_ne_zero _)

theorem firstCuspFrame_period_one (w : ℝ) (hw : 0<w) :
    inFrame (firstCuspFrame w) (parabolicA w)=unipotent 1 := by
  let r := Real.exp (Real.log w/2)
  have hr : r≠0 := Real.exp_ne_zero _
  have hr2 : r^2=w := by
    calc
      _ = Real.exp (Real.log w/2+Real.log w/2) := by rw [Real.exp_add]; ring
      _ = Real.exp (Real.log w) := by congr 1; ring
      _ = w := Real.exp_log hw
  have hP : firstCuspFrame w=WP.Geometry.HyperbolicModel.Axial.Classification.diagonalPair
      r r⁻¹ (mul_inv_cancel₀ hr) := by
    apply Subtype.ext
    rw [firstCuspFrame_matrix]
    rfl
  have hd := dilation_conjugate_A r hr 1
  rw [←hP,hr2,mul_one] at hd
  have ha : parabolicA 1=unipotent 1 := rfl
  change (firstCuspFrame w)⁻¹*parabolicA w*firstCuspFrame w=unipotent 1
  rw [←hd]
  simpa only [inv_mul_cancel_left,mul_assoc,mul_inv_cancel_right,inv_mul_cancel,mul_one] using ha

theorem firstCuspFrame_entry_smooth (i j : Fin 2) :
    ContDiffOn ℝ ⊤ (fun w : ℝ => firstCuspFrame w i j) (Ioi 0) := by
  have heq : (fun w : ℝ => firstCuspFrame w i j)=
      (fun w : ℝ => (!![Real.exp (Real.log w/2),0;0,(Real.exp (Real.log w/2))⁻¹]) i j) := by
    funext w
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) (firstCuspFrame_matrix w)
  rw [heq]
  fin_cases i <;> fin_cases j <;> norm_num
  all_goals fun_prop (disch := intro w hw; first | exact Real.exp_ne_zero _ | exact ne_of_gt hw)

theorem secondCuspFrame_period_one (w : ℝ) (hw : 0<w) :
    inFrame (secondCuspFrame w) (parabolicB w)=unipotent 1 := by
  calc
    _ = inFrame (firstCuspFrame w) (parabolicA w) := by
      rw [←WP.V5.Spectral.HeckeIndexTwoProof.inversion_conjugate_A]
      unfold inFrame secondCuspFrame
      group
    _ = unipotent 1 := firstCuspFrame_period_one w hw

theorem secondCuspFrame_entry_smooth (i j : Fin 2) :
    ContDiffOn ℝ ⊤ (fun w : ℝ => secondCuspFrame w i j) (Ioi 0) := by
  simp only [secondCuspFrame,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact (contDiffOn_const.mul (firstCuspFrame_entry_smooth 0 j)).add
    (contDiffOn_const.mul (firstCuspFrame_entry_smooth 1 j))

theorem firstCuspFrame_action (w : ℝ) (hw : 0<w) (z : ℍ) :
    ((firstCuspFrame w • z : ℍ) : ℂ)=(w:ℂ)*(z:ℂ) := by
  rw [firstCuspFrame,diagonal_smul]
  simp only [UpperHalfPlane.coe_pos_real_smul,Real.exp_log hw]
  rfl

theorem secondCuspFrame_action (w : ℝ) (hw : 0<w) (z : ℍ) :
    ((secondCuspFrame w • z : ℍ) : ℂ)= -((w:ℂ)*(z:ℂ))⁻¹ := by
  rw [secondCuspFrame,mul_smul]
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  delta heckeInversion
  norm_num
  rw [firstCuspFrame_action w hw z]
  ring

/-- These are the ORIGINAL coordinates in the ORIGINAL actual SL frames,
with no parameter-dependent choice of an arbitrary cusp representative. -/
theorem normalized_frame_coordinates (w : ℝ) (z : ℍ) :
    cuspCoordinates (firstCuspFrame w) (firstCuspFrame w • z)=horizontalCoordinates z ∧
    cuspCoordinates (secondCuspFrame w) (secondCuspFrame w • z)=horizontalCoordinates z := by
  constructor
  · change horizontalCoordinates ((firstCuspFrame w)⁻¹ • (firstCuspFrame w • z))=_
    rw [inv_smul_smul]
  · change horizontalCoordinates ((secondCuspFrame w)⁻¹ • (secondCuspFrame w • z))=_
    rw [inv_smul_smul]

/-- The real two-dimensional expressions of the actual normalized cusp
charts are genuinely smooth in parameter and physical point. -/
theorem first_cusp_chart_expression_smooth :
    ContDiff ℝ ⊤ (fun (p : ℝ × ℂ) => (p.1:ℂ)*p.2) := by
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd

theorem second_cusp_chart_expression_smooth :
    ContDiffOn ℝ ⊤ (fun (p : ℝ × ℂ) => -((p.1:ℂ)*p.2)⁻¹)
      (Ioi 0 ×ˢ {z : ℂ | 0<z.im}) := by
  have hm : ContDiff ℝ ⊤ (fun (p : ℝ × ℂ) => (p.1:ℂ)*p.2) :=
    first_cusp_chart_expression_smooth
  apply (hm.contDiffOn.inv ?_).neg
  intro p hp
  apply mul_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hp.1)
  · intro hz
    have hpim : 0<p.2.im := hp.2
    rw [hz] at hpim
    norm_num at hpim

end WP.V5.Stage1.FunnelSmoothFamily
