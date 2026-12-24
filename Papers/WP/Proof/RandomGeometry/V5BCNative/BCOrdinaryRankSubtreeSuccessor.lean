import Mathlib.Data.List.Lex

/-! In a genuine preorder, the first vertex after an entire subtree is
reached by returning along last-child edges and moving to an ancestor's child. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private theorem lex_divergingRanks {p q : List ℕ} (h : p < q) (hPrefix : ¬ p <+: q) :
    ∃ a i j pTail qTail, p = a ++ i :: pTail ∧ q = a ++ j :: qTail ∧ i < j := by
  induction p generalizing q with
  | nil => exact (hPrefix List.nil_prefix).elim
  | cons i p ih =>
    cases q with
    | nil => exact (List.not_lex_nil h).elim
    | cons j q =>
      rcases List.cons_lt_cons_iff.mp h with hij | ⟨hij, hTail⟩
      · exact ⟨[], i, j, p, q, rfl, rfl, hij⟩
      subst j
      have hNo : ¬ p <+: q := by
        rintro ⟨extra, he⟩
        exact hPrefix ⟨extra, by simp only [List.cons_append, he]⟩
      obtain ⟨a, k, l, pTail, qTail, hp, hq, hlt⟩ := ih hTail hNo
      exact ⟨i :: a, k, l, pTail, qTail, congrArg (i :: ·) hp, congrArg (i :: ·) hq, hlt⟩

private theorem lex_divergingRanks_lt (a : List ℕ) {i j : ℕ} (hij : i < j)
    (p q : List ℕ) : a ++ i :: p < a ++ j :: q :=
  List.Lex.append_left _ (List.Lex.rel hij) a

private theorem lex_divergingRanks_not_prefix (a : List ℕ) {i j : ℕ} (hij : i ≠ j)
    (p q : List ℕ) : ¬ (a ++ i :: p) <+: a ++ j :: q := by
  rintro ⟨extra, h⟩
  have ht : i :: (p ++ extra) = j :: q := by
    apply (List.append_right_inj a).mp
    simpa only [List.append_assoc, List.cons_append] using h
  exact hij (List.cons.inj ht).1

private theorem short_childRank_prefix_le (a q : List ℕ) (j : ℕ) :
    a ++ [j] ≤ a ++ j :: q := by
  cases q with
  | nil => exact le_rfl
  | cons k q => exact (show a ++ j :: [] < a ++ j :: k :: q from
      List.Lex.append_left _ (List.Lex.cons List.Lex.nil) a).le

/-- The first address after the subtree at `q` is an immediate child of a
strict ancestor. Every intervening returned edge is a last-child edge
when the actual child ranks form initial segments. -/
theorem ordinaryRank_afterSubtree_returns_lastChild_edges
    (L : List (List ℕ)) (hPrefix : ∀ p ∈ L, ∀ d : ℕ, p.take d ∈ L)
    {q next : List ℕ} (hMem : next ∈ L) (hAfter : q < next) (hOutside : ¬ q <+: next)
    (hNext : ∀ r ∈ L, q < r → ¬ q <+: r → next ≤ r) :
    ∃ (a : List ℕ) (i j : ℕ) (tail : List ℕ),
      q = a ++ i :: tail ∧ next = a ++ [j] ∧ i < j ∧
        ∀ (b suffix : List ℕ) (k : ℕ), tail = b ++ k :: suffix →
          (a ++ [i] ++ b ++ [k + 1]) ∉ L := by
  obtain ⟨a, i, j, tail, nextTail, hq, hn, hij⟩ := lex_divergingRanks hAfter hOutside
  have hShort : a ++ [j] ∈ L := by
    have ht := hPrefix next hMem (a ++ [j]).length
    rw [hn, show a ++ j :: nextTail = (a ++ [j]) ++ nextTail by simp [List.append_assoc],
      List.take_left] at ht
    exact ht
  have hNextShort : next ≤ a ++ [j] := hNext _ hShort
    (hq.symm ▸ lex_divergingRanks_lt a hij tail [])
    (hq.symm ▸ lex_divergingRanks_not_prefix a hij.ne tail [])
  have hnShort : next = a ++ [j] := le_antisymm hNextShort (hn.symm ▸ short_childRank_prefix_le a nextTail j)
  refine ⟨a, i, j, tail, hq, hnShort, hij, ?_⟩
  intro b suffix k ht hLater
  let r := a ++ [i] ++ b ++ [k + 1]
  have hq' : q = (a ++ [i] ++ b) ++ k :: suffix := by simp [hq, ht, List.append_assoc]
  have hr' : r = a ++ i :: (b ++ [k + 1]) := by simp [r, List.append_assoc]
  have hlt : q < r := by
    rw [hq']
    exact lex_divergingRanks_lt (a ++ [i] ++ b) (Nat.lt_succ_self k) suffix []
  have hNo : ¬ q <+: r := by
    rw [hq']
    exact lex_divergingRanks_not_prefix (a ++ [i] ++ b) (Nat.lt_succ_self k).ne suffix []
  have hrNext : r < next := by
    rw [hr', hnShort]
    exact lex_divergingRanks_lt a hij _ []
  exact (not_lt_of_ge (hNext r hLater hlt hNo)) hrNext

/-- If a subtree ends the entire preorder, every ancestor edge on the
return to the root is a last-child edge. -/
theorem ordinaryRank_finalSubtree_returns_lastChild_edges
    (L : List (List ℕ)) {q : List ℕ}
    (hFinal : ∀ r ∈ L, q < r → ¬ q <+: r → False)
    (b tail : List ℕ) (k : ℕ) (hq : q = b ++ k :: tail) : (b ++ [k + 1]) ∉ L := by
  intro h
  exact hFinal _ h
    (hq.symm ▸ lex_divergingRanks_lt b (Nat.lt_succ_self k) tail [])
    (hq.symm ▸ lex_divergingRanks_not_prefix b (Nat.lt_succ_self k).ne tail [])

private theorem rankAt_lt_of_index_lt (L : List (List ℕ)) (hOrder : L.Pairwise (· < ·))
    {i j : ℕ} {p q : List ℕ} (hi : L[i]? = some p) (hj : L[j]? = some q) (hij : i < j) :
    p < q := by
  obtain ⟨hI, hx⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hJ, hy⟩ := List.getElem?_eq_some_iff.mp hj
  rw [← hx, ← hy]
  exact List.pairwise_iff_getElem.mp hOrder i j hI hJ hij

private theorem subtree_exit_le_of_nonprefix (L : List (List ℕ)) (hOrder : L.Pairwise (· < ·))
    {i k j : ℕ} {q r : List ℕ} (hQ : L[i]? = some q) (hR : L[j]? = some r)
    (hBlock : ∀ a u, i ≤ a → a < k → L[a]? = some u → q <+: u)
    (hAfter : q < r) (hOutside : ¬ q <+: r) : k ≤ j := by
  by_contra hK
  have hJ : j < k := Nat.lt_of_not_ge hK
  have hI : i ≤ j := by
    by_contra hn
    have hLt := rankAt_lt_of_index_lt L hOrder hR hQ (Nat.lt_of_not_ge hn)
    exact (lt_asymm hAfter hLt)
  exact hOutside (hBlock j r hI hJ hR)

/-- A genuine block of subtree addresses, followed by a vertex outside the
block, gives the last-child return decomposition at its exact exit index. -/
theorem ordinaryRank_indexedSubtreeExit_returns_lastChild_edges
    (L : List (List ℕ)) (hOrder : L.Pairwise (· < ·))
    (hPrefix : ∀ p ∈ L, ∀ d : ℕ, p.take d ∈ L) {i k : ℕ} {q next : List ℕ}
    (hQ : L[i]? = some q) (hK : L[k]? = some next) (hI : i < k)
    (hBlock : ∀ a u, i ≤ a → a < k → L[a]? = some u → q <+: u)
    (hOutside : ¬ q <+: next) :
    ∃ (a : List ℕ) (j l : ℕ) (tail : List ℕ),
      q = a ++ j :: tail ∧ next = a ++ [l] ∧ j < l ∧
        ∀ (b suffix : List ℕ) (u : ℕ), tail = b ++ u :: suffix →
          (a ++ [j] ++ b ++ [u + 1]) ∉ L := by
  have hAfter := rankAt_lt_of_index_lt L hOrder hQ hK hI
  have hMem := List.mem_iff_getElem?.mpr ⟨k, hK⟩
  apply ordinaryRank_afterSubtree_returns_lastChild_edges L hPrefix hMem hAfter hOutside
  intro r hr hQr hOut
  obtain ⟨j, hJ⟩ := List.mem_iff_getElem?.mp hr
  rcases lt_or_eq_of_le (subtree_exit_le_of_nonprefix L hOrder hQ hJ hBlock hQr hOut) with hlt | heq
  · exact (rankAt_lt_of_index_lt L hOrder hK hJ hlt).le
  · subst j
    exact (Option.some.inj (hK.symm.trans hJ)).le

/-- The actual block that ends at the final index gives the last-child
return all the way back to the root. -/
theorem ordinaryRank_terminalSubtreeBlock_returns_lastChild_edges
    (L : List (List ℕ)) (hOrder : L.Pairwise (· < ·)) {q : List ℕ} {i : ℕ}
    (hQ : L[i]? = some q)
    (hBlock : ∀ a u, i ≤ a → a < L.length → L[a]? = some u → q <+: u)
    (b tail : List ℕ) (k : ℕ) (hq : q = b ++ k :: tail) : (b ++ [k + 1]) ∉ L := by
  apply ordinaryRank_finalSubtree_returns_lastChild_edges L _ b tail k hq
  intro r hr hQr hOut
  obtain ⟨j, hJ⟩ := List.mem_iff_getElem?.mp hr
  exact (Nat.not_le_of_lt (List.getElem?_eq_some_iff.mp hJ).choose)
    (subtree_exit_le_of_nonprefix L hOrder hQ hJ hBlock hQr hOut)

end WP.V5.Brownian.BC.OrdinaryOffspring
