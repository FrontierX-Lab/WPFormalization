import Papers.WP.Proof.Spectral.Funnel.PingPong.FreeParabolicRepresentation
import Papers.WP.Proof.Local.Representation.PSLAction

/-! Removal of the actual SL centre preserves faithfulness, rather than
postulating a lift of a model surface group. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Local WP.V5.Local.Representation
open scoped UpperHalfPlane MatrixGroups

def sourcePSLHom (w : ℝ) : FreeGroup Bool→*PSL2 :=
  (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))).comp (sourceHom w)

lemma sourcePSLHom_smul (w : ℝ) (x : FreeGroup Bool) (z : ℍ) :
    sourcePSLHom w x • z=sourceHom w x • z := rfl

/-- The effective homomorphism is also faithful: no nonempty reduced word
can act as the ineffective central matrix. -/
theorem sourcePSLHom_injective (w : ℝ) (hw : 2 < w) :
    Function.Injective (sourcePSLHom w) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra hn
  have hm:=sourceHom_moves_I w hw x hn
  have he:=congrArg (fun a:PSL2=>a • UpperHalfPlane.I) hx
  rw [sourcePSLHom_smul,one_smul] at he
  exact hm he

lemma sourcePSLHom_range (w : ℝ) :
    (sourcePSLHom w).range=
      (Subgroup.closure {WP.V5.Task2.CriticalMoving.parabolicA w,
        WP.V5.Task2.CriticalMoving.parabolicB w}).map
        (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))) := by
  unfold sourcePSLHom
  rw [MonoidHom.range_comp,sourceHom_range]

/-- The effective group has an explicit open annulus gap at I. -/
theorem sourcePSLHom_norm_gap (w : ℝ) (hw : 2 < w) (x : FreeGroup Bool) (hx : x ≠ 1) :
    (w-1 ≤ ‖((sourcePSLHom w x • UpperHalfPlane.I:ℍ):ℂ)‖) ∨
      (‖((sourcePSLHom w x • UpperHalfPlane.I:ℍ):ℂ)‖ ≤ (w-1)⁻¹) := by
  rw [sourcePSLHom_smul,sourceHom_toWord]
  have hr:=FreeGroup.isReduced_toWord (x:=x)
  have hn : x.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx
  cases he : x.toWord with
  | nil => exact False.elim (hn he)
  | cons p l =>
    rw [he] at hr
    exact reduced_word_norm_gap w hw p l hr

end WP.V5.Spectral.FunnelPingPongProof
