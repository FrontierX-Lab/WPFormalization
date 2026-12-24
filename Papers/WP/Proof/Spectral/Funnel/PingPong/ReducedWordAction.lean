import Papers.WP.Proof.Spectral.Funnel.PingPong.ReducedWordSectors

/-! True action of every freely reduced literal source word. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open scoped UpperHalfPlane MatrixGroups

def sourceWord (w : ℝ) (l : List (Bool×Bool)) : SL(2,ℝ) := (l.map (sourceLetter w)).prod

lemma sourceWord_cons (w : ℝ) (p : Bool×Bool) (l : List (Bool×Bool)) :
    sourceWord w (p::l)=sourceLetter w p*sourceWord w l := rfl

lemma signed_coordinate_I (a : Bool) : signedCoordinate a UpperHalfPlane.I=0 := by
  cases a <;> simp [signedCoordinate,UpperHalfPlane.coe_I,Complex.inv_I]

/-- No root/filling/classical discreteness premise occurs: this is proved by
induction on the actual freely reduced letter word. -/
theorem reduced_word_sector (w : ℝ) (hw : 2 < w) (p : Bool×Bool)
    (l : List (Bool×Bool)) (hr : FreeGroup.IsReduced (p::l)) :
    WordSector w p (sourceWord w (p::l) • UpperHalfPlane.I) := by
  induction l generalizing p with
  | nil =>
    simp only [sourceWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    apply sector_after_letter
    rw [signed_coordinate_I]
    norm_num
  | cons q l ih =>
    have ht : FreeGroup.IsReduced (q::l) := (FreeGroup.isReduced_cons_cons.mp hr).2
    have hrel := (FreeGroup.isReduced_cons_cons.mp hr).1
    have hs:=ih q ht
    rw [sourceWord_cons,mul_smul]
    by_cases he : p.1=q.1
    · have hpq : p=q := Prod.ext he (hrel he)
      rw [hpq]
      exact sector_after_same_letter w hw q _ hs
    · apply sector_after_letter
      have hop : p.1= !q.1 := by
        cases hp : p.1 <;> cases hq : q.1 <;> simp_all
      rw [hop]
      exact opposite_coordinate_small w hw q _ hs

/-- Every nonempty freely reduced word moves I. In particular even the
ineffective central matrix −1 cannot be represented by such a word. -/
theorem reduced_word_moves_I (w : ℝ) (hw : 2 < w) (p : Bool×Bool)
    (l : List (Bool×Bool)) (hr : FreeGroup.IsReduced (p::l)) :
    sourceWord w (p::l) • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
  intro he
  have h:=reduced_word_sector w hw p l hr
  unfold WordSector at h
  rw [he,signed_coordinate_I,mul_zero] at h
  linarith

/-- The actual norm of the displaced I lies outside a fixed open annulus. -/
theorem reduced_word_norm_gap (w : ℝ) (hw : 2 < w) (p : Bool×Bool)
    (l : List (Bool×Bool)) (hr : FreeGroup.IsReduced (p::l)) :
    (w-1 ≤ ‖((sourceWord w (p::l) • UpperHalfPlane.I:ℍ):ℂ)‖) ∨
      (‖((sourceWord w (p::l) • UpperHalfPlane.I:ℍ):ℂ)‖ ≤ (w-1)⁻¹) := by
  have h:=sector_norm_coordinate w p _ (reduced_word_sector w hw p l hr)
  cases hp : p.1
  · right
    simp only [hp,Bool.false_eq_true,↓reduceIte,norm_inv] at h
    have hi:=inv_anti₀ (by linarith : 0 < w-1) h
    simpa only [inv_inv] using hi
  · left
    simpa only [hp,↓reduceIte] using h

end WP.V5.Spectral.FunnelPingPongProof
