import Papers.WP.Proof.Spectral.Hecke.Definitions
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup

/-! The literal source involution acts with order2 after removing the centre;
the actual A/B subgroup is genuinely free and excludes that involution. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeIndexTwoProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

lemma inversion_conjugate_A (w : ℝ) :
    heckeInversion*parabolicA w*heckeInversion⁻¹=parabolicB w := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv]
  unfold heckeInversion parabolicA parabolicB
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

lemma inversion_square : heckeInversion*heckeInversion= -(1:SL(2,ℝ)) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  unfold heckeInversion
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

lemma inversion_action_square :
    (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion*
      (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion=1 := by
  rw [←map_mul,inversion_square]
  apply Equiv.ext
  intro z
  change (-(1:SL(2,ℝ))) • z=z
  rw [WP.Geometry.HyperbolicModel.Axial.neg_smul,one_smul]

lemma inversion_fixes_I : heckeInversion • UpperHalfPlane.I=UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  unfold heckeInversion
  norm_num

lemma inversion_action_ne_one :
    (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion ≠ 1 := by
  intro he
  let z : ℍ := ⟨2*Complex.I,by norm_num⟩
  have hz:=congrArg (fun f:Equiv.Perm ℍ=>((f z:ℍ):ℂ)) he
  change ((heckeInversion • z:ℍ):ℂ)=(z:ℂ) at hz
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hz
  unfold heckeInversion at hz
  norm_num [z] at hz
  have hc:=(div_eq_iff (by norm_num : (2:ℂ)*Complex.I ≠ 0)).mp hz
  have hreal:=congrArg Complex.re hc
  norm_num [Complex.mul_re,Complex.mul_im] at hreal

/-- This is proved from the actual free SL action, not assumed as a parity
or finite-index/model property. -/
lemma inversion_action_not_mem_twoParabolic (w : ℝ) (hw : 2 < w) :
    (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion ∉ twoParabolicGroup w := by
  let _ := twoParabolicSLGroup_free w hw
  intro h
  change (MulAction.toPermHom (SL(2,ℝ)) ℍ) heckeInversion∈
    (twoParabolicSLGroup w).map (MulAction.toPermHom (SL(2,ℝ)) ℍ) at h
  obtain ⟨M,hM,he⟩:=h
  let m : twoParabolicSLGroup w := ⟨M,hM⟩
  have hm : m • UpperHalfPlane.I=UpperHalfPlane.I := by
    change M • UpperHalfPlane.I=UpperHalfPlane.I
    have hI:=congrArg (fun f:Equiv.Perm ℍ=>f UpperHalfPlane.I) he
    exact hI.trans inversion_fixes_I
  have hm1 : m=1 := IsCancelSMul.eq_one_of_smul hm
  have hM1 : M=1 := congrArg Subtype.val hm1
  rw [hM1,map_one] at he
  exact inversion_action_ne_one he.symm

end WP.V5.Spectral.HeckeIndexTwoProof
