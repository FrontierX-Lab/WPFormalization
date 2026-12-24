import Papers.WP.Proof.Spectral.Funnel.PingPong.ReducedWordAction

/-! The actual source A/B homomorphism is faithful; no generic free-group
or desired model-geometry assumption is supplied. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open scoped UpperHalfPlane MatrixGroups

def sourceHom (w : ℝ) : FreeGroup Bool→*SL(2,ℝ) := FreeGroup.lift (sourceGenerator w)

lemma sourceHom_mk (w : ℝ) (l : List (Bool×Bool)) :
    sourceHom w (FreeGroup.mk l)=sourceWord w l := by
  unfold sourceHom sourceWord
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  intro p _
  rcases p with ⟨a,b⟩
  cases b <;> simp only [sourceLetter,Bool.false_eq_true,↓reduceIte,Bool.cond_false,
    Bool.cond_true,zpow_neg_one,zpow_one]

lemma sourceHom_toWord (w : ℝ) (x : FreeGroup Bool) :
    sourceHom w x=sourceWord w x.toWord := by
  rw [←FreeGroup.mk_toWord (x:=x),sourceHom_mk,FreeGroup.toWord_mk,
    FreeGroup.reduce_toWord]

/-- The image of a nontrivial free word cannot even fix the base point. -/
theorem sourceHom_moves_I (w : ℝ) (hw : 2 < w) (x : FreeGroup Bool) (hx : x ≠ 1) :
    sourceHom w x • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
  rw [sourceHom_toWord]
  have hr:=FreeGroup.isReduced_toWord (x:=x)
  have hn : x.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hx
  cases he : x.toWord with
  | nil => exact False.elim (hn he)
  | cons p l =>
    rw [he] at hr
    exact reduced_word_moves_I w hw p l hr

/-- Faithful literal SL representation, in particular no central −1 word. -/
theorem sourceHom_injective (w : ℝ) (hw : 2 < w) : Function.Injective (sourceHom w) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra hn
  have h:=sourceHom_moves_I w hw x hn
  rw [hx,one_smul] at h
  exact h rfl

lemma sourceHom_range (w : ℝ) :
    (sourceHom w).range=Subgroup.closure {parabolicA w,parabolicB w} := by
  unfold sourceHom
  rw [FreeGroup.range_lift_eq_closure]
  congr 1
  ext M
  constructor
  · rintro ⟨b,rfl⟩
    cases b <;> simp [sourceGenerator]
  · rintro (rfl|rfl)
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩

end WP.V5.Spectral.FunnelPingPongProof
