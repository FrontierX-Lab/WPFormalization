import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourArcParity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourGridArc
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedPhysicalContourPairing

/-! Each edge separated by the original contour arc contributes its two
actual directed visits to the arc's odd-pair count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev OriginalContourEdge (t : FiniteTree) :=
  {p : List Bool // p ∈ contourAddresses (decode t.1 t.2)}

private def readVisit (t : FiniteTree) (j : PhysicalContourRank t) :
    OriginalContourEdge t × Bool :=
  (⟨(physicalContourVisit t j).1, Finset.mem_image.mpr
    ⟨_, List.mem_toFinset.mpr (List.get_mem _ j),rfl⟩⟩, (physicalContourVisit t j).2)

private theorem physicalContourVisit_atIndex (t : FiniteTree) (p : OriginalContourEdge t)
    (b : Bool) :
    physicalContourVisit t ⟨(finiteContourEdgeVisits t).idxOf (p.val,b),
      contourIdxOf_lt p.property b⟩ = (p.val,b) := List.getElem_idxOf _

private def physicalContourRank_readEquiv (t : FiniteTree) :
    PhysicalContourRank t ≃ OriginalContourEdge t × Bool where
  toFun := readVisit t
  invFun z := ⟨(finiteContourEdgeVisits t).idxOf (z.1.val,z.2), contourIdxOf_lt z.1.property z.2⟩
  left_inv j := by
    apply Fin.ext
    exact (contourEdgeVisits_nodup (decode t.1 t.2)).idxOf_getElem j.val j.isLt
  right_inv z := by
    have h := physicalContourVisit_atIndex t z.1 z.2
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · change (physicalContourVisit t ⟨(finiteContourEdgeVisits t).idxOf (z.1.val,z.2),
        contourIdxOf_lt z.1.property z.2⟩).2 = z.2
      exact congrArg Prod.snd h

/-- At an original contour corner, these visits have only one of the
two directed occurrences of their own edge on the arc. -/
def physicalContourArcOdd (t : FiniteTree) (s u : ℕ) (j : PhysicalContourRank t) : Prop :=
  contourGridArc s u j.val ↔ ¬ contourGridArc s u (physicalContourEdgeFlip t j).val

/-- Edges whose original opening status differs between the two
specified physical grid corners. -/
def contourGridSeparatedEdges (T : AngleTree) (s u : ℕ) : Finset (List Bool) :=
  (contourGridOpenEdges T s \ contourGridOpenEdges T u) ∪
    (contourGridOpenEdges T u \ contourGridOpenEdges T s)

set_option maxHeartbeats 1300000 in
-- The address and direction equivalence carries a dependent validity proof.
private theorem physicalContourArcOdd_read (t : FiniteTree) (s u : ℕ)
    (p : OriginalContourEdge t) (b : Bool) :
    physicalContourArcOdd t s u ((physicalContourRank_readEquiv t).symm (p,b)) ↔
      p.val ∈ contourGridSeparatedEdges (decode t.1 t.2) s u := by
  let e := physicalContourRank_readEquiv t
  let j := e.symm (p,b)
  let j' := e.symm (p,!b)
  have hFlip : physicalContourEdgeFlip t j = j' := by
    apply (physicalContourEdgeFlip_iff t j j').mpr
    have hj : physicalContourVisit t j = (p.val,b) := physicalContourVisit_atIndex t p b
    have hj' : physicalContourVisit t j' = (p.val,!b) := physicalContourVisit_atIndex t p (!b)
    rw [hj,hj']
    exact ⟨rfl,rfl⟩
  let a := (finiteContourEdgeVisits t).idxOf (p.val,true)
  let c := (finiteContourEdgeVisits t).idxOf (p.val,false)
  have hOrder : a ≤ c := contourEntering_le_returning _ p.property
  have hMemS : p.val ∈ contourGridOpenEdges (decode t.1 t.2) s ↔ a < s ∧ s ≤ c := by
    exact (Finset.mem_filter).trans (and_iff_right p.property)
  have hMemU : p.val ∈ contourGridOpenEdges (decode t.1 t.2) u ↔ a < u ∧ u ≤ c := by
    exact (Finset.mem_filter).trans (and_iff_right p.property)
  have hArc := contourGridArc_pair_parity (s := s) (t := u) hOrder
  have hJ : j.val = (finiteContourEdgeVisits t).idxOf (p.val,b) := rfl
  have hJ' : j'.val = (finiteContourEdgeVisits t).idxOf (p.val,!b) := rfl
  change physicalContourArcOdd t s u j ↔ _
  unfold physicalContourArcOdd contourGridSeparatedEdges
  rw [hFlip,hJ,hJ']
  simp only [Finset.mem_union,Finset.mem_sdiff,hMemS,hMemU]
  cases b
  · change (contourGridArc s u c ↔ ¬ contourGridArc s u a) ↔ _
    tauto
  · change (contourGridArc s u a ↔ ¬ contourGridArc s u c) ↔ _
    tauto

/-- The odd original visit count is twice the number of physical edges
separating the two actual contour corners. -/
theorem physicalContourArcOdd_count (t : FiniteTree) (s u : ℕ) :
    Nat.card {j : PhysicalContourRank t // physicalContourArcOdd t s u j} =
      2 * (contourGridSeparatedEdges (decode t.1 t.2) s u).card := by
  classical
  let T := decode t.1 t.2
  let e := physicalContourRank_readEquiv t
  let C := contourGridSeparatedEdges T s u
  have hSub : C ⊆ contourAddresses T := by
    intro p hp
    simp only [C,contourGridSeparatedEdges,Finset.mem_union,Finset.mem_sdiff] at hp
    rcases hp with h | h <;> exact (Finset.mem_filter.mp h.1).1
  let pack : {z : OriginalContourEdge t × Bool // z.1.val ∈ C} ≃
      ({p : List Bool // p ∈ C} × Bool) :=
    { toFun := fun z => (⟨z.val.1.val,z.property⟩,z.val.2)
      invFun := fun p => ⟨(⟨p.1.val,hSub p.1.property⟩,p.2),p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let oddRank : {j : PhysicalContourRank t // physicalContourArcOdd t s u j} ≃
      {z : OriginalContourEdge t × Bool // z.1.val ∈ C} := by
    apply e.subtypeEquiv
    intro j
    have h := physicalContourArcOdd_read t s u (e j).1 (e j).2
    change physicalContourArcOdd t s u (e.symm ((e j).1,(e j).2)) ↔ _ at h
    rw [show ((e j).1,(e j).2) = e j from rfl, e.symm_apply_apply] at h
    exact h
  have hBool : Nat.card Bool = 2 := by
    simpa only [Nat.card_eq_fintype_card] using (by decide : Fintype.card Bool = 2)
  rw [Nat.card_congr (oddRank.trans pack),Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,
    hBool,Nat.mul_comm]

end WP.V5.Brownian.BC
