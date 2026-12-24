import Papers.WP.Proof.Spectral.Funnel.Cuffs.ActualParabolicCuffs

/-! Distinct actual primitive parabolic classes, also after reversal. This
still does not assert completeness of the cusp catalogue. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelCuffProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

lemma free_A_B_not_conjugate (c : FreeGroup Bool) :
    ¬(FreeGroup.of false=c*FreeGroup.of true*c⁻¹ ∨
      FreeGroup.of false=c*(FreeGroup.of true)⁻¹*c⁻¹) := by
  have hA : (exponentSum true (FreeGroup.of true)).toAdd=1 := by
    unfold exponentSum
    rw [FreeGroup.lift_apply_of]
    rfl
  have hB : (exponentSum true (FreeGroup.of false)).toAdd=0 := by
    unfold exponentSum
    rw [FreeGroup.lift_apply_of]
    rfl
  rintro (he|he)
  all_goals have h:=congrArg (fun x=>(exponentSum true x).toAdd) he
  all_goals simp only [map_mul,map_inv,toAdd_mul,toAdd_inv,hA,hB] at h
  all_goals omega

/-- The A and B cusp candidates are NOT conjugate, even after reversal,
in the SAME actual ambient group. -/
theorem actual_A_B_not_conjugate (w : ℝ) (hw : 2 < w) :
    ¬∃ c : (parabolicSurfaceGroup w hw).val.group,
      (QuotientGroup.mk (parabolicB w):PSL2)=
        (c:PSL2)*(QuotientGroup.mk (parabolicA w):PSL2)*(c:PSL2)⁻¹ ∨
      (QuotientGroup.mk (parabolicB w):PSL2)=
        (c:PSL2)*(QuotientGroup.mk (parabolicA w):PSL2)⁻¹*(c:PSL2)⁻¹ := by
  have hA : sourcePSLHom w (FreeGroup.of true)=(QuotientGroup.mk (parabolicA w):PSL2) :=
    sourcePSLHom_of w true
  have hB : sourcePSLHom w (FreeGroup.of false)=(QuotientGroup.mk (parabolicB w):PSL2) :=
    sourcePSLHom_of w false
  rintro ⟨c,h⟩
  obtain ⟨x,hx⟩:=c.property
  apply free_A_B_not_conjugate x
  rcases h with he|he
  · left
    apply sourcePSLHom_injective w hw
    simpa only [map_mul,map_inv,hA,hB,hx] using he
  · right
    apply sourcePSLHom_injective w hw
    simpa only [map_mul,map_inv,hA,hB,hx] using he

end WP.V5.Spectral.FunnelCuffProof
