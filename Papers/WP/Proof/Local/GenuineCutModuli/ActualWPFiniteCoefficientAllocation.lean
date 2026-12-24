import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! Pure coordinate bookkeeping for one distinguished original
label, one deleted merger label, and two complementary allocations
of a finite set of inherited labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Finset Function
open scoped BigOperators

namespace WP.V5.GenuineChildCut.Logistic

variable {α β : Type*} {n : ℕ}

/-- Move the distinguished label to the first slot and keep the
remaining original labels in increasing order. -/
def physicalRootFirst (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' 0).trans (finSuccEquiv' i).symm

@[simp] theorem physicalRootFirst_zero (i : Fin (n + 1)) : physicalRootFirst i 0 = i := by
  simp [physicalRootFirst]

@[simp] theorem physicalRootFirst_succ (i : Fin (n + 1)) (j : Fin n) :
    physicalRootFirst i j.succ = i.succAbove j := by
  have h : finSuccEquiv' (0 : Fin (n + 1)) j.succ = some j := by
    simpa only [Fin.succAbove_zero] using finSuccEquiv'_succAbove (0 : Fin (n + 1)) j
  rw [physicalRootFirst, Equiv.trans_apply, h, finSuccEquiv'_symm_some]

/-- Enumerating an inherited tuple by deleting just one label
agrees with eraseIdx in the original coefficient list. -/
theorem physical_ofFn_succAbove (j : Fin (n + 1)) (d : Fin (n + 1) → α) :
    List.ofFn (d ∘ j.succAbove) = (List.ofFn d).eraseIdx j.val := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx_of_lt, List.length_ofFn, j.isLt]
  · intro k hk₀ hk₁
    have hk : k < n := by simpa only [List.length_ofFn] using hk₀
    rw [List.getElem_ofFn, List.getElem_eraseIdx]
    by_cases h : k < j.val
    · have hj : Fin.castSucc (⟨k, hk⟩ : Fin n) < j := h
      simp only [dite_eq_left h, List.getElem_ofFn, Function.comp_apply,
        Fin.succAbove_of_castSucc_lt _ _ hj]
      rfl
    · have hj : j ≤ Fin.castSucc (⟨k, hk⟩ : Fin n) := by exact Nat.le_of_not_gt h
      simp only [dite_eq_right h, List.getElem_ofFn, Function.comp_apply,
        Fin.succAbove_of_le_castSucc _ _ hj]
      rfl

/-- The literal complementary allocations of the original marks
have the indicated increasing order on each of their two sides. -/
def physicalComplementSideOrder (S : Finset (Fin n)) :
    Fin S.card ⊕ Fin Sᶜ.card ≃ Fin n :=
  (Equiv.sumCongr (S.orderIsoOfFin rfl).toEquiv
    ((Sᶜ.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => mem_compl)))).trans
    (Equiv.sumCompl (fun j => j ∈ S))

@[simp] theorem physicalComplementSideOrder_left (S : Finset (Fin n)) (j : Fin S.card) :
    physicalComplementSideOrder S (.inl j) = S.orderEmbOfFin rfl j :=
  rfl

@[simp] theorem physicalComplementSideOrder_right (S : Finset (Fin n)) (j : Fin Sᶜ.card) :
    physicalComplementSideOrder S (.inr j) = Sᶜ.orderEmbOfFin rfl j :=
  rfl

/-- Restrict a single assignment of degrees to the two actual
label subsets. Every pair of assignments has a unique combination. -/
def physicalComplementAssignments (S : Finset (Fin n)) (α : Type*) :
    (Fin n → α) ≃ (Fin S.card → α) × (Fin Sᶜ.card → α) :=
  (Equiv.arrowCongr (physicalComplementSideOrder S).symm (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem physicalComplementAssignments_first (S : Finset (Fin n)) (d : Fin n → α) :
    (physicalComplementAssignments S α d).1 = d ∘ S.orderEmbOfFin rfl :=
  rfl

@[simp] theorem physicalComplementAssignments_second (S : Finset (Fin n)) (d : Fin n → α) :
    (physicalComplementAssignments S α d).2 = d ∘ Sᶜ.orderEmbOfFin rfl :=
  rfl

/-- The two independent child degree sums reassemble into the single
parent assignment on the same original inherited labels. -/
theorem physical_sum_complement_assignments [Fintype α] [AddCommMonoid β]
    (S : Finset (Fin n)) (f : (Fin S.card → α) → (Fin Sᶜ.card → α) → β) :
    (∑ d : Fin S.card → α, ∑ e : Fin Sᶜ.card → α, f d e) =
      ∑ v : Fin n → α, f (v ∘ S.orderEmbOfFin rfl) (v ∘ Sᶜ.orderEmbOfFin rfl) := by
  let F (p : (Fin S.card → α) × (Fin Sᶜ.card → α)) := f p.1 p.2
  calc
    _ = ∑ p, F p := (Fintype.sum_prod_type F).symm
    _ = _ := (Fintype.sum_equiv (physicalComplementAssignments S α) _ F (fun _ => rfl)).symm

/-- External monomial factors combine without changing any original
label or inserting a factor from a relabelling. -/
theorem physical_prod_complement [CommMonoid α] (S : Finset (Fin n)) (f : Fin n → α) :
    (∏ j : Fin S.card, f (S.orderEmbOfFin rfl j)) *
      (∏ j : Fin Sᶜ.card, f (Sᶜ.orderEmbOfFin rfl j)) =
      ∏ j, f j := by
  let E := physicalComplementSideOrder S
  let F (j : Fin S.card ⊕ Fin Sᶜ.card) := f (E j)
  calc
    _ = ∏ j, F j := (Fintype.prod_sum_type F).symm
    _ = _ := Fintype.prod_equiv E F f (fun _ => rfl)

/-- An unaffected degree tuple and the degree of its deleted label
combine as the same original labelled degree vector. -/
theorem physical_sum_inserted_assignment [Fintype α] [AddCommMonoid β]
    (j : Fin (n + 1)) (f : α → (Fin n → α) → β) :
    (∑ k : α, ∑ d : Fin n → α, f k d) =
      ∑ d : Fin (n + 1) → α, f (d j) (d ∘ j.succAbove) := by
  let F (p : α × (Fin n → α)) := f p.1 p.2
  let E := Fin.insertNthEquiv (fun _ : Fin (n + 1) => α) j
  calc
    _ = ∑ p, F p := (Fintype.sum_prod_type F).symm
    _ = _ := Fintype.sum_equiv E F _ (fun x => by
      let v : Fin (n + 1) → α := E x
      have h : E.symm v = x := E.symm_apply_apply x
      have hHead : v j = x.1 := congrArg Prod.fst h
      have hTail : v ∘ j.succAbove = x.2 := congrArg Prod.snd h
      change f x.1 x.2 = f (v j) (v ∘ j.succAbove)
      rw [hHead, hTail])

/-- The untouched monomial factors and the same deleted label factor
combine with no residual permutation weight. -/
theorem physical_prod_inserted [CommMonoid α] (j : Fin (n + 1)) (f : Fin (n + 1) → α) :
    f j * ∏ k, f (j.succAbove k) = ∏ k, f k :=
  (Fin.prod_univ_succAbove f j).symm

end WP.V5.GenuineChildCut.Logistic
