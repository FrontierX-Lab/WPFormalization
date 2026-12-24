import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourVertexRotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Fin

/-! The actual opposite-edge operation and cyclic traversal constrain
the corner orbits. At the tree Euler cardinality, each vertex has a
single ordered orbit of incident corners. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv Equiv.Perm SimpleGraph

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

private abbrev LeftRanks := {i : Fin n // i < p.flip i}

/-- Count the old unoriented edges by their earlier departure rank. -/
private def cornerPairEquiv : Fin n ≃ (LeftRanks c p × Bool) where
  toFun i := if h : i < p.flip i then (⟨i,h⟩,false) else
    (⟨p.flip i,by
      rw [p.involutive]
      exact lt_of_le_of_ne (le_of_not_gt h) (p.flip_ne_self i)⟩,true)
  invFun j := if j.2 then p.flip j.1.val else j.1.val
  left_inv i := by
    dsimp only
    by_cases h : i < p.flip i
    · simp [h]
    · simpa [h] using p.involutive i
  right_inv := by
    rintro ⟨⟨i,hi⟩,b⟩
    cases b
    · simp [hi]
    · have hn : ¬ p.flip i < p.flip (p.flip i) := by
        rw [p.involutive]
        exact not_lt_of_gt hi
      simpa [hn] using p.involutive i

private abbrev CornerOrbit := Quotient (SameCycle.setoid (p.cornerTurn c))

private def cornerOrbit (i : Fin n) : CornerOrbit c p := ⟦i⟧

private theorem cornerOrbit_turn (i : Fin n) :
    cornerOrbit c p (p.cornerTurn c i) = cornerOrbit c p i :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl _ _))

private theorem cornerOrbit_next (i : Fin n) :
    cornerOrbit c p (finRotate n i) = cornerOrbit c p (p.flip i) := by
  have h : p.cornerTurn c (finRotate n i) = p.flip i := by
    simp only [OppositeCornerPairing.cornerTurn,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [←h,cornerOrbit_turn]

private theorem corner_preserved {i j : Fin n} (h : (p.cornerTurn c).SameCycle i j) :
    c.vertex i = c.vertex j := by
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  rw [←hk]
  clear hk h j
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply,p.cornerTurn_vertex]
    exact ih

private def cornerOrbitVertex : CornerOrbit c p → V :=
  Quotient.lift c.vertex (fun _ _ h => corner_preserved c p h)

private theorem cornerOrbitVertex_surjective : Function.Surjective (cornerOrbitVertex c p) := by
  intro v
  obtain ⟨i,rfl⟩ := c.visits v
  exact ⟨cornerOrbit c p i,rfl⟩

private def cornerOrbitGraph : SimpleGraph (CornerOrbit c p) where
  Adj a b := a ≠ b ∧ ∃ i, cornerOrbit c p i = a ∧ cornerOrbit c p (p.flip i) = b
  symm := ⟨by
    rintro a b ⟨hn,i,ha,hb⟩
    exact ⟨hn.symm,p.flip i,hb,by rw [p.involutive,ha]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem cornerOrbitReachable_next (i : Fin n) :
    (cornerOrbitGraph c p).Reachable (cornerOrbit c p i) (cornerOrbit c p (finRotate n i)) := by
  rw [cornerOrbit_next]
  by_cases h : cornerOrbit c p i = cornerOrbit c p (p.flip i)
  · rw [h]
  · exact Adj.reachable ⟨h,i,rfl,rfl⟩

private theorem cornerOrbitGraph_connected (hN : 2 ≤ n) : (cornerOrbitGraph c p).Connected := by
  let i₀ : Fin n := ⟨0,c.size_pos⟩
  have : Nonempty (CornerOrbit c p) := ⟨cornerOrbit c p i₀⟩
  refine ⟨?_⟩
  intro a b
  refine Quotient.inductionOn₂ a b fun i j => ?_
  have hSupp (q : Fin n) : q ∈ (finRotate n).support := by
    rw [support_finRotate_of_le hN]
    exact Finset.mem_univ q
  have hO := (isCycle_finRotate_of_le hN).sameCycle
    (mem_support.mp (hSupp i)) (mem_support.mp (hSupp j))
  obtain ⟨k,hk⟩ := hO.exists_nat_pow_eq
  change (cornerOrbitGraph c p).Reachable (cornerOrbit c p i) (cornerOrbit c p j)
  rw [←hk]
  clear hk hO j
  induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
    rw [pow_succ',mul_apply]
    exact ih.trans (cornerOrbitReachable_next c p _)

private def cornerPairEdge (i : LeftRanks c p) : Sym2 (CornerOrbit c p) :=
  s(cornerOrbit c p i.val,cornerOrbit c p (p.flip i.val))

private theorem cornerPairEdge_covers (e : (cornerOrbitGraph c p).edgeSet) :
    ∃ i : LeftRanks c p, cornerPairEdge c p i = e.val := by
  rcases e with ⟨e,he⟩
  revert he
  refine Sym2.inductionOn e fun a b he => ?_
  change (cornerOrbitGraph c p).Adj a b at he
  obtain ⟨_,i,hi,hj⟩ := he
  by_cases h : i < p.flip i
  · exact ⟨⟨i,h⟩,by simp [cornerPairEdge,hi,hj]⟩
  · have h' : p.flip i < p.flip (p.flip i) := by
      rw [p.involutive]
      exact lt_of_le_of_ne (le_of_not_gt h) (p.flip_ne_self i)
    refine ⟨⟨p.flip i,h'⟩,?_⟩
    change s(cornerOrbit c p (p.flip i),cornerOrbit c p (p.flip (p.flip i))) = s(a,b)
    rw [p.involutive i,hi,hj,Sym2.eq_swap]

private theorem cornerOrbit_card_bound (hN : 2 ≤ n) (m : ℕ) (hn : n = 2*m) :
    Nat.card (CornerOrbit c p) ≤ m+1 := by
  have hEdges := (cornerOrbitGraph_connected c p hN).card_vert_le_card_edgeSet_add_one
  choose f hf using cornerPairEdge_covers c p
  have hLe := Nat.card_le_card_of_injective f (by
    intro a b h
    apply Subtype.ext
    rw [←hf a,←hf b,h])
  have hPairs := Nat.card_congr (cornerPairEquiv c p)
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  have hFin : Nat.card (Fin n) = n := by simp
  rw [Nat.card_prod,hBool,hFin] at hPairs
  omega

/-- For the original tree Euler cardinality, the corner turn has
exactly the actual vertex fibers as its rotation orbits. -/
theorem cornerTurn_sameCycle_iff_vertex (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
    (i j : Fin n) : (p.cornerTurn c).SameCycle i j ↔ c.vertex i = c.vertex j := by
  have hPos := c.size_pos
  have hLe := cornerOrbit_card_bound c p (by omega) m hN
  have hSurj := cornerOrbitVertex_surjective c p
  have hOther := Nat.card_le_card_of_surjective (cornerOrbitVertex c p) hSurj
  have hCard : Nat.card (CornerOrbit c p) = Nat.card V := by omega
  have hInj := ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hSurj,hCard⟩).injective
  exact ⟨corner_preserved c p,fun h =>
    Quotient.exact (hInj (show cornerOrbitVertex c p (cornerOrbit c p i) =
      cornerOrbitVertex c p (cornerOrbit c p j) from h))⟩

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
