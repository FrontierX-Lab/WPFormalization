import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic

/-! For the actual first-height-return pairing, the common open
edges of two contour times are precisely the edges at a minimum
of the contour height between those times. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

variable {n : ℕ} (p : Equiv.Perm (Fin n))

/-- An original upward visit remains open through its opposite visit. -/
def activeReturnEdges (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < k ∧ k ≤ (p i).val)

@[simp] theorem mem_activeReturnEdges (k : ℕ) (i : Fin n) :
    i ∈ activeReturnEdges p k ↔ i.val < k ∧ k ≤ (p i).val := by
  simp [activeReturnEdges]

@[simp] theorem activeReturnEdges_zero : activeReturnEdges p 0 = ∅ := by
  ext i
  simp

/-- A traversal adds its own open edge on ascent and removes its
opposite open edge on descent. -/
theorem activeReturnEdges_succ (hInv : Function.Involutive p) (k : Fin n) :
    activeReturnEdges p (k.val+1) =
      if k < p k then insert k (activeReturnEdges p k.val)
      else (activeReturnEdges p k.val).erase (p k) := by
  split_ifs with hUp
  · ext i
    simp only [mem_activeReturnEdges,Finset.mem_insert]
    constructor
    · intro hi
      by_cases he : i = k
      · exact Or.inl he
      · have hh : i.val ≠ k.val := fun v => he (Fin.ext v)
        exact Or.inr ⟨by omega,by omega⟩
    · rintro (rfl | ⟨hi,hEnd⟩)
      · exact ⟨Nat.lt_succ_self _,hUp⟩
      · have hNe : (p i).val ≠ k.val := by
          intro hEq
          have he : p i = k := Fin.ext hEq
          have hj : i = p k := (hInv i).symm.trans (congrArg p he)
          rw [hj] at hi
          change k.val < (p k).val at hUp
          omega
        exact ⟨by omega,by omega⟩
  · ext i
    simp only [mem_activeReturnEdges,Finset.mem_erase]
    constructor
    · intro hi
      refine ⟨?_,?_,by omega⟩
      · intro he
        rw [he,hInv k] at hi
        omega
      · have hNe : i.val ≠ k.val := by
          intro he
          have he' : i = k := Fin.ext he
          subst i
          apply hUp
          exact hi.2
        omega
    · rintro ⟨hi,hs,he⟩
      have hNe : (p i).val ≠ k.val := by
        intro hEq
        exact hi ((hInv i).symm.trans (congrArg p (Fin.ext hEq)))
      exact ⟨by omega,by omega⟩

/-- The number of open edges follows exactly the up and down steps
of the original contour height. -/
theorem card_activeReturnEdges_eq_of_height_steps (hInv : Function.Involutive p)
    (hNoFixed : ∀ i, p i ≠ i) (height : ℕ → ℕ) (hZero : height 0 = 0)
    (hUp : ∀ i : Fin n, i < p i → height (i.val+1) = height i.val + 1)
    (hDown : ∀ i : Fin n, p i < i → height (i.val+1) + 1 = height i.val)
    (k : ℕ) (hk : k ≤ n) : (activeReturnEdges p k).card = height k := by
  induction k with
  | zero => simp [hZero]
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    have ih' : (activeReturnEdges p i.val).card = height i.val := ih (by omega)
    change (activeReturnEdges p (i.val+1)).card = height (i.val+1)
    rw [activeReturnEdges_succ p hInv i]
    by_cases h : i < p i
    · have hNot : i ∉ activeReturnEdges p i.val := by simp
      rw [ite_eq_left h, Finset.card_insert_of_notMem hNot, ih', hUp i h]
    · have h' := lt_of_le_of_ne (le_of_not_gt h) (hNoFixed i)
      have hMem : p i ∈ activeReturnEdges p i.val :=
        (mem_activeReturnEdges p _ _).mpr ⟨h', by rw [hInv i]⟩
      rw [ite_eq_right h, Finset.card_erase_of_mem hMem, ih']
      have hs := hDown i h'
      omega

/-- The exact first-height-return condition identifies common
ancestral edges by the height at an intervening minimizer. -/
theorem activeReturnEdges_inter_of_min (height : ℕ → ℕ)
    (hReturn : ∀ i : Fin n, i < p i →
      height ((p i).val+1) = height i.val ∧
      ∀ k, i.val < k → k ≤ (p i).val → height i.val < height k)
    (s r t : ℕ) (hsr : s ≤ r) (hrt : r ≤ t)
    (hMin : ∀ k, s ≤ k → k ≤ t → height r ≤ height k) :
    activeReturnEdges p s ∩ activeReturnEdges p t = activeReturnEdges p r := by
  ext i
  simp only [Finset.mem_inter,mem_activeReturnEdges]
  constructor
  · intro h
    exact ⟨by omega,by omega⟩
  · intro h
    have hj : i < p i := Nat.lt_of_lt_of_le h.1 h.2
    have hDepth := (hReturn i hj).2 r h.1 h.2
    have hLeft : i.val < s := by
      by_contra! hFail
      exact (not_lt_of_ge (hMin i.val hFail (by omega))) hDepth
    have hRight : t ≤ (p i).val := by
      by_contra! hFail
      have hLast := hMin ((p i).val+1) (by omega) (by omega)
      rw [(hReturn i hj).1] at hLast
      exact (not_lt_of_ge hLast) hDepth
    exact ⟨⟨hLeft,by omega⟩,⟨by omega,hRight⟩⟩

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
