import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredCuspSlideIncidenceFrames
import Papers.WP.Proof.Local.GenuineCutModuli.PantsSpanningTreeCut

/-! Translate a prescribed cusp slide into the original numbered physical
slots, keeping the independent orientations of retained waists. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function

namespace WP.V5.BoundaryRelabelProposal

/-- Name every native half-side by its chosen frame. -/
def pantsSlotFrame {n r : ℕ} (s : Fin r → Bool) : Equiv.Perm (Slot n r) :=
  let f : Slot n r → Slot n r
    | .inl i => .inl i
    | .inr (e,b) => .inr (e,if s e then b.rev else b)
  have hInv : Involutive f := by
    intro x
    rcases x with i | ⟨e,b⟩
    · rfl
    · cases h : s e <;> simp [f,h]
  ⟨f,f,hInv,hInv⟩

/-- The chosen edge frames compose independently on each physical cuff. -/
theorem pantsSlotFrame_comp {n r : ℕ} (s t : Fin r → Bool) (x : Slot n r) :
    pantsSlotFrame t (pantsSlotFrame s x) = pantsSlotFrame (fun i => s i != t i) x := by
  rcases x with i | ⟨e,b⟩
  · rfl
  · cases hs : s e <;> cases ht : t e <;> simp [pantsSlotFrame,hs,ht]

/-- Read the given incidence in the same frame on every ordered slot. -/
theorem reorientPantsIncidence_eq_comp {n r : ℕ} {V : Type*}
    (a : Incidence n r V) (s : Fin r → Bool) (x : Slot n r) :
    reorientPantsIncidence a s x = a (pantsSlotFrame s x) := by
  rcases x with i | ⟨e,b⟩ <;> rfl

private theorem apply_slot_frame_swap {n r : ℕ} (s : Fin r → Bool) (p q x : Slot n r) :
    pantsSlotFrame s (Equiv.swap p q x) =
      Equiv.swap (pantsSlotFrame s p) (pantsSlotFrame s q) (pantsSlotFrame s x) := by
  let f : Equiv.Perm (Slot n r) := pantsSlotFrame s
  by_cases hp : x = p
  · subst x
    rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
  by_cases hq : x = q
  · subst x
    rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hp hq,Equiv.swap_apply_of_ne_of_ne (f.injective.ne hp) (f.injective.ne hq)]

/-- A prescribed elementary A-move names two genuine exterior slots
in the original physical orientation, on opposite shores of the cuff. -/
theorem pantsGraphAMove_in_original_physical_slots {n r : ℕ} {V : Type*}
    (a : Incidence n r V) (s : Fin r → Bool) (b : Incidence n r V)
    (h : pantsGraphAMove (reorientPantsIncidence a s) b) :
    ∃ (e : Fin r) (p q : Slot n r),
      (∀ j : Fin 2, p ≠ .inr (e,j)) ∧ (∀ j : Fin 2, q ≠ .inr (e,j)) ∧
      a (.inr (e,0)) ≠ a (.inr (e,1)) ∧
      a p = a (.inr (e,0)) ∧ a q = a (.inr (e,1)) ∧
      ∀ x, b x = a (Equiv.swap p q (pantsSlotFrame s x)) := by
  obtain ⟨⟨e,j⟩,p,q,hN,hP,hQ,hOffP,hOffQ,hB⟩ := h
  let f : Equiv.Perm (Slot n r) := pantsSlotFrame s
  let t : Fin 2 := if s e then j.rev else j
  have hF : f (.inr (e,j)) = .inr (e,t) := rfl
  have hF' : f (.inr (e,j.rev)) = .inr (e,t.rev) := by
    cases hs : s e <;> simp [f,pantsSlotFrame,t,hs]
  simp only [reorientPantsIncidence_eq_comp] at hN hP hQ
  change a (f (.inr (e,j))) ≠ a (f (.inr (e,j.rev))) at hN
  change a (f p) = a (f (.inr (e,j))) at hP
  change a (f q) = a (f (.inr (e,j.rev))) at hQ
  rw [hF,hF'] at hN
  rw [hF] at hP
  rw [hF'] at hQ
  have hTargets (x : Slot n r) : b x = a (Equiv.swap (f p) (f q) (f x)) := by
    have hAt : b x = a (f (Equiv.swap p q x)) :=
      (congrFun hB x).trans (reorientPantsIncidence_eq_comp a s _)
    rw [apply_slot_frame_swap] at hAt
    exact hAt
  have hFin (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hSign (g : Fin 2) : g = t ∨ g = t.rev := by
    rcases hFin t with ht | ht <;> rcases hFin g with hg | hg <;> rw [ht,hg] <;> decide
  have hPoff (g : Fin 2) : f p ≠ .inr (e,g) := by
    intro hEq
    rcases hSign g with rfl | rfl
    · exact hOffP (f.injective (hEq.trans hF.symm))
    · exact hN (hP.symm.trans (congrArg a hEq))
  have hQoff (g : Fin 2) : f q ≠ .inr (e,g) := by
    intro hEq
    rcases hSign g with rfl | rfl
    · exact hN ((congrArg a hEq).symm.trans hQ)
    · exact hOffQ (f.injective (hEq.trans hF'.symm))
  rcases hFin t with ht | ht
  · rw [ht] at hP hQ hN
    rw [show (0 : Fin 2).rev = 1 by decide] at hQ hN
    exact ⟨e,f p,f q,hPoff,hQoff,hN,hP,hQ,hTargets⟩
  · rw [ht] at hP hQ hN
    rw [show (1 : Fin 2).rev = 0 by decide] at hQ hN
    refine ⟨e,f q,f p,hQoff,hPoff,hN.symm,hQ,hP,fun x => ?_⟩
    rw [Equiv.swap_comm]
    exact hTargets x

/-- The cusp-slide case of the original physical exterior slot exchange. -/
theorem cuspSlide_in_original_physical_slots {n r : ℕ} {V : Type*}
    (a : Incidence n r V) (s : Fin r → Bool) (b : Incidence n r V)
    (h : cuspSlide (reorientPantsIncidence a s) b) :
    ∃ (e : Fin r) (p q : Slot n r),
      (∀ j : Fin 2, p ≠ .inr (e,j)) ∧ (∀ j : Fin 2, q ≠ .inr (e,j)) ∧
      a (.inr (e,0)) ≠ a (.inr (e,1)) ∧
      a p = a (.inr (e,0)) ∧ a q = a (.inr (e,1)) ∧
      ∀ x, b x = a (Equiv.swap p q (pantsSlotFrame s x)) := by
  obtain ⟨i,e,q,hP,hN,hQ,hOff,hB⟩ := h
  exact pantsGraphAMove_in_original_physical_slots a s b
    ⟨e,.inl i,q,fun hEq => hN (hP.trans hEq),hP,hQ,Sum.inl_ne_inr,hOff,hB⟩

#print axioms cuspSlide_in_original_physical_slots
#print axioms pantsSlotFrame_comp

end WP.V5.BoundaryRelabelProposal
