import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PantsGraphCuspSlides

/-! Moving the end of an off-path branch shifts the unique missing cusp
towards a tree endpoint until the number of branch vertices decreases. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace WP.V5.BoundaryRelabelProposal

variable {n r : ℕ} {V : Type*} [Fintype V]

local instance : DecidableEq V := Classical.decEq V

/-- In a trivalent opened tree these are its degree-three vertices. -/
def pantsVerticesWithoutCusps (a : Incidence n r V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∀ j : Fin n, a (.inl j) ≠ v

@[simp] theorem mem_pantsVerticesWithoutCusps
    (a : Incidence n r V) (v : V) :
    v ∈ pantsVerticesWithoutCusps a ↔ ∀ j : Fin n, a (.inl j) ≠ v := by
  classical
  simp [pantsVerticesWithoutCusps]

/-- In a swap from a vertex carrying a cusp to a vertex without one, that
vertex gains the cusp. The old cusp vertex becomes a branch only when it
carried that single cusp. -/
theorem pantsVerticesWithoutCusps_branch_swap
    (a : Incidence n r V) (i : Fin n) (s : HalfEdge r)
    (hNe : a (.inl i) ≠ a (.inr s)) :
    let u := a (.inl i)
    let v := a (.inr s)
    let b := a ∘ Equiv.swap (Sum.inl i) (Sum.inr s)
    let moved := pantsVerticesWithoutCusps a
    v ∈ moved →
      pantsVerticesWithoutCusps b = moved.erase v ∪
        ({u} : Finset V).filter (fun _ => ∀ j : Fin n, j ≠ i → a (.inl j) ≠ u) := by
  classical
  dsimp only
  intro hv
  let u := a (.inl i)
  let v := a (.inr s)
  let b := a ∘ Equiv.swap (Sum.inl i) (Sum.inr s)
  have hOne : b (.inl i) = v := by simp [b,v]
  have hOther (j : Fin n) (hj : j ≠ i) : b (.inl j) = a (.inl j) := by
    have hp : (Sum.inl j : Slot n r) ≠ Sum.inl i := fun h => hj (Sum.inl.inj h)
    have hq : (Sum.inl j : Slot n r) ≠ Sum.inr s := Sum.inl_ne_inr
    change a ((Equiv.swap (Sum.inl i) (Sum.inr s)) (Sum.inl j)) = _
    rw [Equiv.swap_apply_of_ne_of_ne hp hq]
  have huOld : u ∉ pantsVerticesWithoutCusps a :=
    fun h => (mem_pantsVerticesWithoutCusps a u |>.mp h i) rfl
  ext z
  change z ∈ pantsVerticesWithoutCusps b ↔
    z ∈ (pantsVerticesWithoutCusps a).erase v ∪
      ({u} : Finset V).filter (fun _ => ∀ j : Fin n, j ≠ i → a (.inl j) ≠ u)
  rw [Finset.mem_union,Finset.mem_erase,Finset.mem_filter,Finset.mem_singleton]
  by_cases hzu : z = u
  · subst z
    rw [mem_pantsVerticesWithoutCusps]
    have hTransport : (∀ j : Fin n, b (.inl j) ≠ u) ↔
        ∀ j : Fin n, j ≠ i → a (.inl j) ≠ u := by
      constructor
      · intro h j hj
        simpa only [hOther j hj] using h j
      · intro h j
        by_cases hj : j = i
        · subst j
          simpa only [hOne] using hNe.symm
        · rw [hOther j hj]
          exact h j hj
    simpa only [huOld,and_false,false_or,eq_self_iff_true,true_and] using hTransport
  · by_cases hzv : z = v
    · subst z
      have hNo : v ∉ pantsVerticesWithoutCusps b :=
        fun h => (mem_pantsVerticesWithoutCusps b v |>.mp h i) hOne
      simp only [hNo,ne_self_iff_false,hzu,false_and,or_false]
    · have hSame : z ∈ pantsVerticesWithoutCusps b ↔ z ∈ pantsVerticesWithoutCusps a := by
        rw [mem_pantsVerticesWithoutCusps,mem_pantsVerticesWithoutCusps]
        constructor <;> intro h j <;> by_cases hj : j = i
        · subst j
          exact Ne.symm hzu
        · rw [← hOther j hj]
          exact h j
        · subst j
          simpa only [hOne] using Ne.symm hzv
        · rw [hOther j hj]
          exact h j
      refine ⟨fun h => Or.inl ⟨hzv,hSame.mp h⟩,?_⟩
      rintro (⟨_,h⟩ | ⟨h,_⟩)
      · exact hSame.mpr h
      · exact (hzu h).elim

/-- Moving a branch into a vertex with two actual labelled cusps removes
one branch vertex, because the receiving cusp leaves another label behind. -/
theorem pantsVerticesWithoutCusps_card_branch_to_leaf
    (a : Incidence n r V) (i j : Fin n) (hij : i ≠ j) (s : HalfEdge r)
    (hSame : a (.inl j) = a (.inl i))
    (hBranch : a (.inr s) ∈ pantsVerticesWithoutCusps a) :
    (pantsVerticesWithoutCusps (a ∘ Equiv.swap (Sum.inl i) (Sum.inr s))).card + 1 =
      (pantsVerticesWithoutCusps a).card := by
  classical
  have hNe : a (.inl i) ≠ a (.inr s) :=
    (mem_pantsVerticesWithoutCusps a (a (.inr s))).mp hBranch i
  have hSwap := pantsVerticesWithoutCusps_branch_swap a i s hNe hBranch
  have hOther : ¬ (∀ k : Fin n, k ≠ i → a (.inl k) ≠ a (.inl i)) :=
    fun h => (h j hij.symm) hSame
  have hEmpty : ({a (.inl i)} : Finset V).filter
      (fun _ => ∀ k : Fin n, k ≠ i → a (.inl k) ≠ a (.inl i)) = ∅ := by
    ext z
    simp [hOther]
  rw [hEmpty, Finset.union_empty] at hSwap
  rw [hSwap, Finset.card_erase_add_one hBranch]

end WP.V5.BoundaryRelabelProposal
