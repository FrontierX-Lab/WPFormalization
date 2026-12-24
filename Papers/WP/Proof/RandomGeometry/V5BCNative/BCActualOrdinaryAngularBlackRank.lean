import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootOrder
import Mathlib.Data.List.Nodup

/-! The actual ordinary outgoing order removes precisely the optional earlier red leaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

private theorem list_filterMap_index_of_some {α β : Type*} (l : List α) (f : α → Option β)
    (n : ℕ) (hn : n < l.length) (y : β) (hy : f l[n] = some y) :
    ∃ m : Fin (l.filterMap f).length, m.val = ((l.take n).filterMap f).length ∧
      (l.filterMap f).get m = y := by
  have h := List.take_append_drop n l
  rw [List.drop_eq_getElem_cons hn] at h
  have hfilter := congrArg (List.filterMap f) h
  rw [List.filterMap_append, List.filterMap_cons, hy] at hfilter
  have hm : ((l.take n).filterMap f).length < (l.filterMap f).length := by
    conv_rhs => rw [← hfilter]
    simp
  refine ⟨⟨_,hm⟩,rfl,?_⟩
  change (l.filterMap f)[((l.take n).filterMap f).length] = y
  simp only [← hfilter, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

private theorem length_filterMap_removeOne {α : Type*} [DecidableEq α]
    (l : List α) (h : l.Nodup) (r : Option α) :
    (l.filterMap (fun a => if h : r ≠ some a then
      some (⟨a,h⟩ : {a // r ≠ some a}) else none)).length =
      l.length - r.elim 0 (fun a => if a ∈ l then 1 else 0) := by
  rw [List.length_filterMap_eq_countP]
  have hKeep : (fun a => (if h : r ≠ some a then
      some (⟨a,h⟩ : {a // r ≠ some a}) else none).isSome) = fun a => decide (r ≠ some a) := by
    funext a
    by_cases h : r ≠ some a <;> simp [h]
  rw [hKeep]
  cases r with
  | none => simp
  | some r =>
    have hCount := List.length_eq_countP_add_countP (l := l) (fun a => decide (r = a))
    have hNeg : (fun a => decide (¬ (decide (r = a) = true))) =
        fun a => decide (some r ≠ some a) := by
      funext a
      by_cases ha : r = a <;> simp [ha]
    rw [hNeg] at hCount
    have hEq : (fun a => decide (r = a)) = (fun a => a == r) := by
      funext a
      rw [Bool.beq_eq_decide_eq]
      by_cases ha : r = a
      · cases ha
        rfl
      · have hb : a ≠ r := Ne.symm ha
        simp [ha,hb]
    rw [hEq, ← List.count_eq_countP] at hCount
    by_cases hm : r ∈ l
    · have hOne := h.count_of_mem hm
      simp only [Option.elim, hm, ↓reduceIte]
      omega
    · have hZero : l.count r = 0 := List.count_eq_zero.mpr hm
      simp only [Option.elim, hm, ↓reduceIte]
      omega

private theorem mem_take_orderedPhysicalLeaf_iff (s : Shape) (r : LeafNodeIndex s)
    (n : ℕ) (hn : n ≤ s.numLeaves) :
    r ∈ ((List.finRange s.numLeaves).map (leafNodeOrder s).symm).take n ↔
      (leafNodeOrder s r).val < n := by
  let l := (List.finRange s.numLeaves).map (leafNodeOrder s).symm
  change r ∈ l.take n ↔ _
  have hlen : l.length = s.numLeaves := by simp [l]
  have hTake : (l.take n).length = n := by rw [List.length_take, hlen, Nat.min_eq_left hn]
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    have hiN : i < n := hTake ▸ hi
    have he' : (leafNodeOrder s).symm ⟨i,by omega⟩ = r := by
      simpa only [l, List.getElem_take, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
        using he
    have hq : i = (leafNodeOrder s r).val := by
      simpa only [Equiv.apply_symm_apply] using congrArg (fun a => (leafNodeOrder s a).val) he'
    omega
  · intro hm
    refine List.mem_iff_getElem.mpr ⟨(leafNodeOrder s r).val,by omega,?_⟩
    simp only [l, List.getElem_take, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact (leafNodeOrder s).symm_apply_apply r

/-- The one-based true black slot rank is the actual physical boundary rank,
minus one exactly when the original red leaf was earlier. -/
theorem ordinaryRootBlackOrderEquiv_rank (p : OrdinaryRootTag)
    (i : Fin (ordinaryRootBlackOrder p).length) :
    let j := ordinaryRootBlackOrderEquiv p i
    let n := (leafNodeOrder p.1 j.val).val
    i.val + 1 = n + 1 -
      p.2.elim 0 (fun r => if (leafNodeOrder p.1 r).val < n then 1 else 0) := by
  classical
  dsimp only
  let j := ordinaryRootBlackOrderEquiv p i
  let n := (leafNodeOrder p.1 j.val).val
  let l := (List.finRange p.1.numLeaves).map (leafNodeOrder p.1).symm
  let f (a : LeafNodeIndex p.1) := if h : p.2 ≠ some a then
    some (⟨a,h⟩ : OrdinaryRootBlackSlot p.1 p.2) else none
  have hn : n < l.length := by simp [l,n]
  have hj : l[n] = j.val := by
    simp only [l, List.getElem_map, List.getElem_finRange]
    exact (leafNodeOrder p.1).symm_apply_apply j.val
  have hf : f l[n] = some j := by
    rw [hj]
    exact dite_eq_left j.property
  obtain ⟨m,hm,hget⟩ := list_filterMap_index_of_some l f n hn j hf
  have hget' : ordinaryRootBlackOrderEquiv p m = j := hget
  have hmi : m = i := (ordinaryRootBlackOrderEquiv p).injective hget'
  have hL : (l.take n).Nodup :=
    ((List.nodup_finRange _).map (leafNodeOrder p.1).symm.injective).take
  have hr : n ≤ p.1.numLeaves := Nat.le_of_lt (leafNodeOrder p.1 j.val).isLt
  have hlen : (l.take n).length = n := by simp [l,List.length_take,Nat.min_eq_left hr]
  have hRank : i.val = n -
      p.2.elim 0 (fun r => if (leafNodeOrder p.1 r).val < n then 1 else 0) := by
    rw [← hmi, hm]
    change ((l.take n).filterMap (fun a => if h : p.2 ≠ some a then
      some (⟨a,h⟩ : {a : LeafNodeIndex p.1 // p.2 ≠ some a}) else none)).length = _
    rw [length_filterMap_removeOne _ hL, hlen]
    cases p.2 with
    | none => rfl
    | some r =>
      simp only [Option.elim]
      exact congrArg (fun j : ℕ => n - j)
        (ite_congr (propext (mem_take_orderedPhysicalLeaf_iff _ r n hr)) (by intros; rfl)
          (by intros; rfl))
  let F (o : Option (LeafNodeIndex p.1)) := o.elim 0
    (fun r => if (leafNodeOrder p.1 r).val < n then 1 else 0)
  have hF (o : Option (LeafNodeIndex p.1)) : F o ≤ n := by
    cases o with
    | none => exact Nat.zero_le _
    | some r =>
      change (if (leafNodeOrder p.1 r).val < n then 1 else 0) ≤ n
      split <;> omega
  change i.val + 1 = n + 1 - F p.2
  change i.val = n - F p.2 at hRank
  have := hF p.2
  omega

end WP.V5.Brownian.BC.OrdinaryOffspring
