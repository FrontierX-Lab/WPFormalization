import Papers.WP.Proof.Local.MarkedSpatialEvent

/-! In preorder a new address adds at most one edge after its longest
common prefix with the previous address. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open OrdinarySpatialCylinder

def Precedes := List.Lex (α := ℕ) (· < ·)

theorem ordered_paths (s : MarkedSpatialShape) :
    List.Pairwise Precedes s.cylinder.rankPaths := by
  induction s with
  | node m q ih =>
    rw [cylinder,rankPaths,List.pairwise_cons]
    constructor
    · intro u hu
      obtain ⟨v,hv,hu⟩ := List.mem_flatten.mp hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
      exact .nil
    rw [List.pairwise_flatten,List.pairwise_ofFn]
    constructor
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      rw [List.pairwise_map]
      exact (ih i).imp fun h => List.Lex.cons h
    · intro i j hij u hu v hv
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      exact List.Lex.rel hij

def nextAddr (u v : List ℕ) : Prop := v.length ≤ shared u v + 1

private theorem forest_chain (L : List (List (List ℕ)))
    (h : ∀ l ∈ L, List.IsChain nextAddr l ∧ ∃ i t, l = [i] :: t) :
    List.IsChain nextAddr L.flatten ∧ ∀ y ∈ L.flatten.head?, ∃ i, y = [i] := by
  induction L with
  | nil => simp
  | cons l L ih =>
    obtain ⟨hl,i,t,rfl⟩ := h l List.mem_cons_self
    obtain ⟨hL,ht⟩ := ih fun l hh => h l (List.mem_cons_of_mem _ hh)
    rw [List.flatten_cons]
    constructor
    · refine hl.append hL ?_
      intro x _ y hy
      obtain ⟨j,rfl⟩ := ht y hy
      exact Nat.succ_le_succ (Nat.zero_le _)
    · simp

theorem chain_paths (s : MarkedSpatialShape) : List.IsChain nextAddr s.cylinder.rankPaths := by
  induction s with
  | node m q ih =>
    let L := List.ofFn fun i => (q i).cylinder.rankPaths.map (List.cons i.val)
    have hh : ∀ l ∈ L, List.IsChain nextAddr l ∧ ∃ i t, l = [i] :: t := by
      intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      constructor
      · rw [List.isChain_map]
        refine (ih i).imp ?_
        intro u v huv
        simp only [nextAddr,List.length_cons,shared,ite_true]
        exact Nat.succ_le_succ huv
      · cases q i with
        | node z f =>
          rw [cylinder,rankPaths,List.map_cons]
          exact ⟨i.val,_,rfl⟩
    obtain ⟨hl,ht⟩ := forest_chain L hh
    rw [cylinder,rankPaths]
    refine hl.cons ?_
    intro y hy
    obtain ⟨i,rfl⟩ := ht y hy
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem shared_left (u v : List ℕ) : shared u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [shared]
  | cons i u ih =>
    cases v with
    | nil => simp [shared]
    | cons j v =>
      simp only [shared,List.length_cons]
      split <;> first | exact Nat.zero_le _ | exact Nat.succ_le_succ (ih v)

theorem shared_comm (u v : List ℕ) : shared u v = shared v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons i u ih =>
    cases v with
    | nil => rfl
    | cons j v => simp only [shared,ih v,eq_comm (a := i)]

theorem shared_refl (u : List ℕ) : shared u u = u.length := by
  induction u <;> simp_all [shared]

theorem shared_triangle (u v w : List ℕ) :
    min (shared u v) (shared v w) ≤ shared u w := by
  induction u generalizing v w with
  | nil => simp [shared]
  | cons i u ih =>
    cases v with
    | nil => simp [shared]
    | cons j v =>
      cases w with
      | nil => simp [shared]
      | cons k w =>
        by_cases hij : i = j
        · subst j
          by_cases hik : i = k
          · subst k
            simp only [shared,ite_true]
            have := ih v w
            omega
          · simp [shared,hik]
        · simp [shared,hij]

theorem shared_middle {u v w : List ℕ} (h : Precedes u v) (h' : Precedes v w) :
    shared u w ≤ v.length := by
  induction u generalizing v w with
  | nil => simp [shared]
  | cons i u ih =>
    cases h with
    | @rel _ _ j v hij =>
      cases h' with
      | @rel _ _ k w hjk =>
        simp [shared,show i ≠ k from (lt_trans hij hjk).ne]
      | cons _ => simp [shared,hij.ne]
    | cons huv =>
      cases h' with
      | rel h => simp [shared,h.ne]
      | cons hvw =>
        simp only [shared,List.length_cons,ite_true]
        exact Nat.succ_le_succ (ih huv hvw)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
