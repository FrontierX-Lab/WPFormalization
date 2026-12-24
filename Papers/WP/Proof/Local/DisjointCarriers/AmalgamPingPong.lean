import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Subgroup

/-! The same-side stabilizer criterion for joining two geodesic-bordered
pieces. A shortest word in the union of the two groups only crosses the
common side with alternating elements outside their common subgroup. -/

set_option autoImplicit false
open Set

namespace WP.V5.Stage1.DisjointCarriers

variable {G X : Type*} [Group G] [MulAction G X]

private def PieceWord (H K : Subgroup G) (w : List G) : Prop :=
  ∀ a ∈ w, a ∈ H ∨ a ∈ K

private def ShortestPieceWord (H K : Subgroup G) (w : List G) : Prop :=
  PieceWord H K w ∧ ∀ v, PieceWord H K v → v.prod = w.prod → w.length ≤ v.length

private theorem exists_pieceWord (H K : Subgroup G) {g : G} (hg : g ∈ H ⊔ K) :
    ∃ w, PieceWord H K w ∧ w.prod = g := by
  have hg' : g ∈ Subgroup.closure ((H : Set G) ∪ K) := by
    simpa only [Subgroup.closure_union, Subgroup.closure_eq] using hg
  clear hg
  induction hg' using Subgroup.closure_induction_left with
  | one => exact ⟨[], by simp [PieceWord], rfl⟩
  | mul_left a ha b _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    have ha' : a ∈ H ∨ a ∈ K := ha
    exact ⟨a :: w, by simpa only [PieceWord, List.forall_mem_cons] using And.intro ha' hw,
      by rw [List.prod_cons,he]⟩
  | inv_mul_cancel a ha b _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hai : a⁻¹ ∈ H ∨ a⁻¹ ∈ K := ha.elim (fun h => Or.inl (H.inv_mem h))
      (fun h => Or.inr (K.inv_mem h))
    exact ⟨a⁻¹ :: w, by simpa only [PieceWord, List.forall_mem_cons] using And.intro hai hw,
      by rw [List.prod_cons,he]⟩

private theorem exists_shortestPieceWord (H K : Subgroup G) {g : G} (hg : g ∈ H ⊔ K) :
    ∃ w, ShortestPieceWord H K w ∧ w.prod = g := by
  classical
  let P (n : ℕ) := ∃ w, PieceWord H K w ∧ w.prod = g ∧ w.length = n
  have h : ∃ n, P n := by
    obtain ⟨w,hw,he⟩ := exists_pieceWord H K hg
    exact ⟨w.length,w,hw,he,rfl⟩
  obtain ⟨w,hw,he,hn⟩ := Nat.find_spec h
  exact ⟨w,⟨hw,fun v hv hEq => hn ▸ Nat.find_min' h ⟨v,hv,hEq.trans he,rfl⟩⟩,he⟩

private theorem shortestPieceWord_tail {H K : Subgroup G} {a : G} {w : List G}
    (h : ShortestPieceWord H K (a :: w)) : ShortestPieceWord H K w := by
  have ha := h.1 a List.mem_cons_self
  refine ⟨fun b hb => h.1 b (List.mem_cons_of_mem _ hb),fun v hv he => ?_⟩
  have hh : PieceWord H K (a :: v) := by
    simpa only [PieceWord,List.forall_mem_cons] using And.intro ha hv
  exact Nat.le_of_succ_le_succ (h.2 (a :: v) hh (by simp only [List.prod_cons,he]))

private theorem shortestPieceWord_adjacent {H K : Subgroup G} {a b : G} {w : List G}
    (h : ShortestPieceWord H K (a :: b :: w)) :
    ¬ (a ∈ H ∧ b ∈ H) ∧ ¬ (a ∈ K ∧ b ∈ K) := by
  have hw := (shortestPieceWord_tail (shortestPieceWord_tail h)).1
  have short : (a*b ∈ H ∨ a*b ∈ K) → False := by
    intro hab
    have hv : PieceWord H K ((a*b) :: w) := by
      simpa only [PieceWord,List.forall_mem_cons] using And.intro hab hw
    have hlen := h.2 ((a*b) :: w) hv (by simp only [List.prod_cons,mul_assoc])
    simp only [List.length_cons] at hlen
    omega
  exact ⟨fun hx => short (Or.inl (H.mul_mem hx.1 hx.2)),
    fun hx => short (Or.inr (K.mul_mem hx.1 hx.2))⟩

private theorem shortestPieceWord_action (H K : Subgroup G) (C U V : Set X)
    (hCU : C ⊆ U) (hCV : Disjoint C V)
    (hH : ∀ a ∈ H, ∀ x ∈ C, a • x ∈ C)
    (hLeft : ∀ a ∈ H, a ∉ K → ∀ x ∈ V, a • x ∈ U ∧ a • x ∉ C)
    (hRight : ∀ a ∈ K, a ∉ H → ∀ x ∈ U, a • x ∈ V)
    (x : X) (hx : x ∈ C) (a : G) (w : List G) (hw : ShortestPieceWord H K (a :: w)) :
    let y := (a :: w).prod • x
    (a ∈ H → y ∈ U) ∧ (a ∈ K → a ∉ H → y ∈ V) ∧ (y ∈ C → (a :: w).prod ∈ H) := by
  induction w generalizing a with
  | nil =>
    simp only [List.prod_cons, List.prod_nil, mul_one]
    refine ⟨fun ha => hCU (hH a ha x hx),fun ha hn => hRight a ha hn x (hCU hx),?_⟩
    intro hy
    by_contra hnot
    have ha := (hw.1 a List.mem_cons_self).resolve_left hnot
    exact (Set.disjoint_left.mp hCV hy) (hRight a ha hnot x (hCU hx))
  | cons b w ih =>
    obtain ⟨hLH,hRK⟩ := shortestPieceWord_adjacent hw
    have hTail := ih b (shortestPieceWord_tail hw)
    have hb := hw.1 b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ha := hw.1 a List.mem_cons_self
    have hAtLeft (haH : a ∈ H) : (a :: b :: w).prod • x ∈ U ∧ (a :: b :: w).prod • x ∉ C := by
      have hbH : b ∉ H := fun h => hLH ⟨haH,h⟩
      have hbK := hb.resolve_left hbH
      have haK : a ∉ K := fun h => hRK ⟨h,hbK⟩
      simpa only [List.prod_cons,mul_smul] using hLeft a haH haK _ (hTail.2.1 hbK hbH)
    have hAtRight (haK : a ∈ K) : (a :: b :: w).prod • x ∈ V := by
      have hbK : b ∉ K := fun h => hRK ⟨haK,h⟩
      have hbH := hb.resolve_right hbK
      have haH : a ∉ H := fun h => hLH ⟨h,hbH⟩
      simpa only [List.prod_cons,mul_smul] using hRight a haK haH _ (hTail.1 hbH)
    exact ⟨fun h => (hAtLeft h).1,fun h _ => hAtRight h,fun h =>
      (ha.elim (fun haH => (hAtLeft haH).2 h) (fun haK => (Set.disjoint_left.mp hCV h) (hAtRight haK))).elim⟩

/-- The subgroup generated by both sides has exactly the original left
stabilizer there. In particular a new orbit identification cannot occur
between two interior points of the same piece. -/
theorem mem_pieceGroup_of_smul_mem_joinedInterior (H K : Subgroup G) (C U V : Set X)
    (hCU : C ⊆ U) (hCV : Disjoint C V)
    (hH : ∀ a ∈ H, ∀ x ∈ C, a • x ∈ C)
    (hLeft : ∀ a ∈ H, a ∉ K → ∀ x ∈ V, a • x ∈ U ∧ a • x ∉ C)
    (hRight : ∀ a ∈ K, a ∉ H → ∀ x ∈ U, a • x ∈ V)
    {g : G} (hg : g ∈ H ⊔ K) {x : X} (hx : x ∈ C) (hgx : g • x ∈ C) : g ∈ H := by
  obtain ⟨w,hw,rfl⟩ := exists_shortestPieceWord H K hg
  cases w with
  | nil => exact H.one_mem
  | cons a w => exact (shortestPieceWord_action H K C U V hCU hCV hH hLeft hRight x hx a w hw).2.2 hgx

/-- A discrete piece with a nonempty open interior that has no new local
returns isolates the identity in the entire subgroup generated by the pieces. -/
theorem discreteTopology_sup_of_interior_return (H K : Subgroup G)
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    [ContinuousSMul G X] [DiscreteTopology K] (D : Set X) (hD : IsOpen D) (hNE : D.Nonempty)
    (hReturn : ∀ g ∈ H ⊔ K, ∀ x ∈ D, g • x ∈ D → g ∈ K) :
    DiscreteTopology (H ⊔ K : Subgroup G) := by
  obtain ⟨x,hx⟩ := hNE
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set K))
  let W : Set (H ⊔ K : Subgroup G) :=
    {a | (a : G) • x ∈ D} ∩ Subtype.val ⁻¹' O
  have hW : IsOpen W := (hD.preimage (continuous_subtype_val.smul continuous_const)).inter
    (hO.preimage continuous_subtype_val)
  apply discreteTopology_of_isOpen_singleton_one
  convert hW using 1
  ext a
  constructor
  · intro ha
    have hOne : (1 : K).val ∈ O := by
      change (1 : K) ∈ Subtype.val ⁻¹' O
      rw [hEq]
      exact Set.mem_singleton _
    have ha' : a = 1 := ha
    subst a
    exact ⟨by simpa using hx,hOne⟩
  · rintro ⟨ha,ho⟩
    have hK := hReturn a a.property x hx ha
    have he : (⟨a.val,hK⟩ : K) = 1 := by
      have hm : (⟨a.val,hK⟩ : K) ∈ Subtype.val ⁻¹' O := ho
      rw [hEq] at hm
      exact hm
    exact Subtype.ext (congrArg (fun x : K => (x : G)) he)

end WP.V5.Stage1.DisjointCarriers
