import Papers.WP.Proof.Spectral.Funnel.Cuffs.FreeCuffPrimitivity
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup

/-! Ambient primitive classes of the actual source group, before the still
separate physical-end/frontier identification. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelCuffProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

lemma primitive_effective_image (f : FreeGroup Bool→*PSL2) (hf : Function.Injective f)
    (a : FreeGroup Bool) (ha : a ≠ 1 ∧ ∀ b m, 2 ≤ m → b^m ≠ a) :
    IsPrimitiveIn f.range (f a) := by
  refine ⟨⟨a,rfl⟩,?_,?_⟩
  · intro he
    exact ha.1 (hf (he.trans (map_one _).symm))
  · intro b hb m hm he
    obtain ⟨x,rfl⟩:=hb
    apply ha.2 x m hm
    apply hf
    simpa only [map_pow] using he

lemma sourcePSLHom_of (w : ℝ) (a : Bool) :
    sourcePSLHom w (FreeGroup.of a)=(QuotientGroup.mk (sourceGenerator w a):PSL2) := by
  unfold sourcePSLHom sourceHom
  rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  rfl

/-- The literal A is primitive in the ENTIRE actual effective group. -/
theorem actual_A_primitive (w : ℝ) (hw : 2 < w) :
    IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
      (QuotientGroup.mk (parabolicA w):PSL2) := by
  have h:=primitive_effective_image (sourcePSLHom w) (sourcePSLHom_injective w hw)
    (FreeGroup.of true) free_A_primitive
  rw [sourcePSLHom_of] at h
  exact h

/-- The literal B is primitive in the ENTIRE actual effective group. -/
theorem actual_B_primitive (w : ℝ) (hw : 2 < w) :
    IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
      (QuotientGroup.mk (parabolicB w):PSL2) := by
  have h:=primitive_effective_image (sourcePSLHom w) (sourcePSLHom_injective w hw)
    (FreeGroup.of false) free_B_primitive
  rw [sourcePSLHom_of] at h
  exact h

/-- The literal AB is primitive; calling it the physical core boundary
requires the separate frontier/end theorem and is NOT assumed here. -/
theorem actual_AB_primitive (w : ℝ) (hw : 2 < w) :
    IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
      (QuotientGroup.mk (parabolicA w*parabolicB w):PSL2) := by
  have h:=primitive_effective_image (sourcePSLHom w) (sourcePSLHom_injective w hw)
    (FreeGroup.of true*FreeGroup.of false) free_AB_primitive
  rw [map_mul,sourcePSLHom_of,sourcePSLHom_of] at h
  exact h

end WP.V5.Spectral.FunnelCuffProof
