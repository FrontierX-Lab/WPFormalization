import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut

/-! Integer twists in the actual Bass--Serre presentation of the
original cuff are automorphisms of the original deck group. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.FN

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} (D : CutSides a)

private theorem cuff_word_mem_left :
    a.deck ∈ componentStabilizer a D.left := by
  apply D.edgeLeft
  rw [D.edgeCyclic]
  exact Subgroup.mem_zpowers _

include D in
private theorem cuff_word_commute_edge (n : ℤ) (z : wallStabilizer a) :
    Commute (a.deck^n) z.val := by
  have hz : z.val ∈ Subgroup.zpowers a.deck := D.edgeCyclic ▸ z.property
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hz
  rw [← hm]
  exact ((Commute.refl a.deck).zpow_left n).zpow_right m

private theorem separatingDeckHom_eq (hD : SeparatingPresentation.{0} D)
    (f g : Deck R.val →* Deck R.val)
    (hL : ∀ x : componentStabilizer a D.left, f x.val = g x.val)
    (hR : ∀ x : componentStabilizer a D.right, f x.val = g x.val) :
    f = g := by
  let l := f.comp (componentStabilizer a D.left).subtype
  let r := f.comp (componentStabilizer a D.right).subtype
  obtain ⟨w,_,hw⟩ := hD.2 (Deck R.val) l r (fun _ => rfl)
  exact (hw f ⟨fun _ => rfl,fun _ => rfl⟩).trans
    (hw g ⟨fun x => (hL x).symm,fun x => (hR x).symm⟩).symm

private theorem nonseparatingDeckHom_eq {S : NonseparatingSides D}
    (hS : NonseparatingPresentation.{0} S)
    (f g : Deck R.val →* Deck R.val)
    (hLetter : f S.stableLetter = g S.stableLetter)
    (hL : ∀ x : componentStabilizer a D.left, f x.val = g x.val) :
    f = g := by
  let l := f.comp (componentStabilizer a D.left).subtype
  obtain ⟨w,_,hw⟩ := hS (Deck R.val) l (f S.stableLetter) (fun x => by
    change (f S.stableLetter)⁻¹*f x.val*f S.stableLetter =
      f (S.stableLetter⁻¹*x.val*S.stableLetter)
    simp only [map_mul,map_inv])
  exact (hw f ⟨rfl,fun _ => rfl⟩).trans
    (hw g ⟨hLetter.symm,fun x => (hL x).symm⟩).symm

/-- On a true dividing cuff, an integer twist fixes the left subgroup
and conjugates the right by the actual primitive cuff word. -/
theorem exists_original_separating_integral_deck_twist
    (hD : SeparatingPresentation.{0} D) (m : ℤ) :
    ∃ f : MulAut (Deck R.val),
      (∀ x : componentStabilizer a D.left, f x.val = x.val) ∧
      ∀ x : componentStabilizer a D.right, f x.val = a.deck^m*x.val*(a.deck^m)⁻¹ := by
  have h (n : ℤ) : ∃ f : Deck R.val →* Deck R.val,
      (∀ x : componentStabilizer a D.left, f x.val = x.val) ∧
      ∀ x : componentStabilizer a D.right, f x.val = a.deck^n*x.val*(a.deck^n)⁻¹ := by
    let l := (componentStabilizer a D.left).subtype
    let r := (MulAut.conj (a.deck^n)).toMonoidHom.comp (componentStabilizer a D.right).subtype
    have hc (z : wallStabilizer a) : l (edgeToLeft D z) = r (edgeToRight D z) := by
      change z.val = a.deck^n*z.val*(a.deck^n)⁻¹
      rw [(cuff_word_commute_edge D n z).eq,mul_inv_cancel_right]
    exact (hD.2 (Deck R.val) l r hc).exists
  choose f hL hR using h
  have hFix (n : ℤ) : f n a.deck = a.deck := hL n ⟨a.deck,cuff_word_mem_left D⟩
  have hInv (n : ℤ) : (f (-n)).comp (f n) = MonoidHom.id _ := by
    apply separatingDeckHom_eq D hD
    · intro x
      change f (-n) (f n x.val) = x.val
      rw [hL,hL]
    · intro x
      change f (-n) (f n x.val) = x.val
      rw [hR n x]
      simp only [map_mul,map_inv,map_zpow,hFix,hR,zpow_neg,inv_inv]
      group
  let F : MulAut (Deck R.val) :=
    { toFun := f m
      invFun := f (-m)
      left_inv := fun x => congrArg (fun g : Deck R.val →* Deck R.val => g x) (hInv m)
      right_inv := fun x => by
        have e := congrArg (fun g : Deck R.val →* Deck R.val => g x) (hInv (-m))
        simpa only [neg_neg,MonoidHom.comp_apply,MonoidHom.id_apply] using e
      map_mul' := (f m).map_mul }
  exact ⟨F,hL m,hR m⟩

/-- On a true nondividing cuff, an integer twist fixes the actual
vertex subgroup and multiplies its named connecting letter on the left. -/
theorem exists_original_nonseparating_integral_deck_twist
    (S : NonseparatingSides D) (hS : NonseparatingPresentation.{0} S) (m : ℤ) :
    ∃ f : MulAut (Deck R.val),
      (∀ x : componentStabilizer a D.left, f x.val = x.val) ∧
      f S.stableLetter = a.deck^m*S.stableLetter := by
  have h (n : ℤ) : ∃ f : Deck R.val →* Deck R.val,
      (∀ x : componentStabilizer a D.left, f x.val = x.val) ∧
      f S.stableLetter = a.deck^n*S.stableLetter := by
    let l := (componentStabilizer a D.left).subtype
    let k := a.deck^n*S.stableLetter
    have hc (z : wallStabilizer a) : k⁻¹*l (edgeToLeft D z)*k = l (edgeConjugateLeft S z) := by
      change (a.deck^n*S.stableLetter)⁻¹*z.val*(a.deck^n*S.stableLetter) =
        S.stableLetter⁻¹*z.val*S.stableLetter
      calc
        _ = S.stableLetter⁻¹*(a.deck^n)⁻¹*(z.val*a.deck^n)*S.stableLetter := by group
        _ = _ := by rw [← (cuff_word_commute_edge D n z).eq]; group
    obtain ⟨f,hLetter,hL⟩ := (hS (Deck R.val) l k hc).exists
    exact ⟨f,hL,hLetter⟩
  choose f hL hLetter using h
  have hFix (n : ℤ) : f n a.deck = a.deck := hL n ⟨a.deck,cuff_word_mem_left D⟩
  have hInv (n : ℤ) : (f (-n)).comp (f n) = MonoidHom.id _ := by
    apply nonseparatingDeckHom_eq D hS
    · change f (-n) (f n S.stableLetter) = S.stableLetter
      rw [hLetter n,map_mul,map_zpow,hFix,hLetter (-n),zpow_neg]
      group
    · intro x
      change f (-n) (f n x.val) = x.val
      rw [hL,hL]
  let F : MulAut (Deck R.val) :=
    { toFun := f m
      invFun := f (-m)
      left_inv := fun x => congrArg (fun g : Deck R.val →* Deck R.val => g x) (hInv m)
      right_inv := fun x => by
        have e := congrArg (fun g : Deck R.val →* Deck R.val => g x) (hInv (-m))
        simpa only [neg_neg,MonoidHom.comp_apply,MonoidHom.id_apply] using e
      map_mul' := (f m).map_mul }
  exact ⟨F,hL m,hLetter m⟩

end WP.V5.Local.FN
