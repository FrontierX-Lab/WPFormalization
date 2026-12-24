import Papers.WP.Proof.Spectral.Hecke.Group.TwoStripRepresentatives
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity

/-! The literal inversion preserves the same actual axes hull. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.QuotientConjugacyProof
open scoped UpperHalfPlane MatrixGroups

private theorem neg_one_comm_SL (g : SL(2,ℝ)) : (-(1:SL(2,ℝ)))*g=g*(-(1:SL(2,ℝ))) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one,Matrix.neg_mul,Matrix.mul_neg,one_mul,mul_one]

private theorem inversion_conjugate_B (w : ℝ) :
    heckeInversion*parabolicB w*heckeInversion⁻¹=parabolicA w := by
  rw [←inversion_conjugate_A]
  calc
    _ = (heckeInversion*heckeInversion)*parabolicA w*(heckeInversion*heckeInversion)⁻¹ := by group
    _ = _ := by
      rw [inversion_square,neg_one_comm_SL,mul_assoc,mul_inv_cancel,mul_one]

/-- The original Hecke inversion sends the actual closed axes hull to itself. -/
theorem actual_core_inversion_mem_iff (s : Waist) (z : ℍ) :
    heckeInversion • z∈CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group ↔
      z∈CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group := by
  let w := 2*Real.cosh (s.val/4)
  let Λ := sourceParabolicAtWaist s.val s.property
  let J : SL(2,ℝ)→*PSL2 := QuotientGroup.mk' _
  let S : PSL2 := J heckeInversion
  let K := CoreCover.coreDomain Λ.val.group
  have hA : (MulAut.conj S) (J (parabolicA w))=J (parabolicB w) := by
    change S*J (parabolicA w)*S⁻¹=_
    rw [show S=J heckeInversion by rfl,←map_inv,←map_mul,←map_mul,inversion_conjugate_A]
  have hB : (MulAut.conj S) (J (parabolicB w))=J (parabolicA w) := by
    change S*J (parabolicB w)*S⁻¹=_
    rw [show S=J heckeInversion by rfl,←map_inv,←map_mul,←map_mul,inversion_conjugate_B]
  have hGen : Λ.val.group=Subgroup.closure {J (parabolicA w),J (parabolicB w)} := by
    change (sourcePSLHom w).range=_
    rw [sourcePSLHom_range,MonoidHom.map_closure,Set.image_pair]
  have hc : Λ.val.group.map (MulAut.conj S).toMonoidHom=Λ.val.group := by
    rw [hGen,MonoidHom.map_closure,Set.image_pair]
    change Subgroup.closure {(MulAut.conj S) (J (parabolicA w)),
      (MulAut.conj S) (J (parabolicB w))}=_
    rw [hA,hB,Set.pair_comm]
  have hK : K=(fun z : ℍ=>S • z) '' K := conjugate_coreDomain Λ Λ S hc
  change S • z∈K ↔ z∈K
  nth_rw 1 [hK]
  exact (MulAction.injective S).mem_set_image

end WP.V5.Spectral.HeckeIndexTwoProof
