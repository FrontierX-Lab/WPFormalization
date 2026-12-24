import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedPhysicalSuccessorVertexCycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.FiniteAddressBridge
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The cells of the successor construction on the actual original finite contour.
Faces are indexed by the old tree edges, and the map edges are indexed by contour visits.
The vertex cycles give the physical vertices together with the new distinguished vertex. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

private theorem sameCycle_iff_iterate {A : Type*} [Finite A] (f : Equiv.Perm A) (x y : A) :
    f.SameCycle x y ↔ ∃ k : ℕ, ((f : A → A)^[k]) x = y := by
  constructor
  · intro h
    simpa only [Equiv.Perm.coe_pow] using h.exists_nat_pow_eq
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using hk⟩

/-- Extract the old physical tree edge (its original address) from a visit. -/
def physicalContourUnderlyingEdge (t : FiniteTree) (i : PhysicalContourRank t) :
    Edge (.inl t) :=
  ⟨(physicalContourVisit t i).1, physicalContourVisit_valid t i⟩

theorem physicalContourUnderlyingEdge_surjective (t : FiniteTree) :
    Function.Surjective (physicalContourUnderlyingEdge t) := by
  intro e
  have hm : (e.val, false) ∈ finiteContourEdgeVisits t := by
    apply List.mem_of_mem_filter
    rw [finiteContourEdgeVisits_filter_actual_edge, ite_eq_left e.property]
    simp
  refine ⟨⟨(finiteContourEdgeVisits t).idxOf (e.val, false),
    List.idxOf_lt_length_of_mem hm⟩, ?_⟩
  apply Subtype.ext
  exact congrArg Prod.fst (List.getElem_idxOf _)

theorem physicalContourUnderlyingEdge_eq_iff (t : FiniteTree) (i j : PhysicalContourRank t) :
    physicalContourUnderlyingEdge t i = physicalContourUnderlyingEdge t j ↔
      j = i ∨ j = physicalContourEdgeFlip t i := by
  constructor
  · intro h
    have hp : (physicalContourVisit t j).1 = (physicalContourVisit t i).1 :=
      congrArg Subtype.val h.symm
    by_cases hd : (physicalContourVisit t j).2 = (physicalContourVisit t i).2
    · left
      have hv : physicalContourVisit t j = physicalContourVisit t i := Prod.ext hp hd
      have hn : (finiteContourEdgeVisits t).Nodup := contourEdgeVisits_nodup _
      apply Fin.ext
      have hi := hn.idxOf_getElem i.val i.isLt
      have hj := hn.idxOf_getElem j.val j.isLt
      change (finiteContourEdgeVisits t).idxOf (physicalContourVisit t i) = i.val at hi
      change (finiteContourEdgeVisits t).idxOf (physicalContourVisit t j) = j.val at hj
      rw [hv, hi] at hj
      exact hj.symm
    · right
      have hflip : (physicalContourVisit t j).2 = !(physicalContourVisit t i).2 := by
        cases hi : (physicalContourVisit t i).2 <;>
          cases hj : (physicalContourVisit t j).2 <;> simp_all
      exact ((physicalContourEdgeFlip_iff t i j).mpr ⟨hp, hflip⟩).symm
  · rintro (rfl | rfl)
    · rfl
    · apply Subtype.ext
      exact (congrArg Prod.fst (physicalContourEdgeFlip_visit t i)).symm

/-- The old root leaf gives the extra vertex of the original tree beyond
the vertices indexed by incoming edge addresses. -/
def physicalOriginalVertexEquivOptionEdge (t : FiniteTree) :
    Vertex (.inl t) ≃ Option (Edge (.inl t)) where
  toFun
    | ⟨none, _⟩ => none
    | ⟨some p, hp⟩ => some ⟨p, hp⟩
  invFun
    | none => ⟨none, trivial⟩
    | some e => ⟨some e.val, e.property⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

variable (t : FiniteTree) (label : Vertex (.inl t) → ℤ)
  (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1)

local notation "D" => Dart (List.length (finiteContourEdgeVisits t))
local notation "C" => physicalFiniteLabelledContour t label hlabel
local notation "P" => physicalOppositeCornerPairing t label hlabel

/-- The cells here are actual permutation orbits of the finite map on successor darts. -/
abbrev PhysicalSuccessorFace := Quotient (Equiv.Perm.SameCycle.setoid ((C).facePermutation P))
abbrev PhysicalSuccessorVertex := Quotient (Equiv.Perm.SameCycle.setoid ((C).vertexRotation P))
abbrev PhysicalSuccessorEdge (t : FiniteTree) :=
  Quotient (Equiv.Perm.SameCycle.setoid
    (dartFlip : Equiv.Perm (Dart (finiteContourEdgeVisits t).length)))

private theorem physicalSuccessorFace_outgoing_eq_iff (i j : PhysicalContourRank t) :
    (⟦(i, false)⟧ : PhysicalSuccessorFace t label hlabel) = ⟦(j, false)⟧ ↔
      physicalContourUnderlyingEdge t i = physicalContourUnderlyingEdge t j := by
  let f := (C).facePermutation P
  have hfour : f ^ 4 = 1 := by
    apply Equiv.ext
    intro d
    simpa only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] using
      (physicalContour_facePermutation_exact_four t label hlabel d).1
  have hord : orderOf f ≤ 4 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hfour)
  rw [physicalContourUnderlyingEdge_eq_iff]
  exact ⟨fun h => by
    have hc : f.SameCycle (i, false) (j, false) := Quotient.exact h
    obtain ⟨k, hk, he⟩ := hc.exists_pow_eq'
    exact ((C).faceOutgoing_iff_paired P i j).mp
      ⟨k, hk.trans_le hord, by simpa only [Equiv.Perm.coe_pow] using he⟩,
    fun h => Quotient.sound ((sameCycle_iff_iterate f _ _).mpr (by
      obtain ⟨k, _, he⟩ := ((C).faceOutgoing_iff_paired P i j).mpr h
      exact ⟨k, he⟩))⟩

private theorem physicalSuccessorFace_outgoing_surjective :
    Function.Surjective (fun i : PhysicalContourRank t =>
      (⟦(i, false)⟧ : PhysicalSuccessorFace t label hlabel)) := by
  intro q
  obtain ⟨d, rfl⟩ := Quotient.exists_rep q
  let f := (C).facePermutation P
  obtain ⟨k, hk⟩ := (C).facePermutation_iterate_reaches_outgoing P d
  let e : D := ((f : D → D)^[k]) d
  have he : e = (e.1, false) := Prod.ext rfl hk
  refine ⟨e.1, ?_⟩
  change (⟦(e.1, false)⟧ : PhysicalSuccessorFace t label hlabel) = ⟦d⟧
  rw [← he]
  exact (Quotient.sound ((sameCycle_iff_iterate f d e).mpr ⟨k, rfl⟩)).symm

/-- Each actual tree edge indexes the face containing the outgoing
successor darts of its two original visits. -/
noncomputable def physicalSuccessorFaceEquivOriginalEdge :
    PhysicalSuccessorFace t label hlabel ≃ Edge (.inl t) := by
  let rank : Edge (.inl t) → PhysicalContourRank t :=
    Function.surjInv (physicalContourUnderlyingEdge_surjective t)
  have hrank : Function.RightInverse rank (physicalContourUnderlyingEdge t) :=
    Function.rightInverse_surjInv (physicalContourUnderlyingEdge_surjective t)
  refine (Equiv.ofBijective (fun e => (⟦(rank e, false)⟧ : PhysicalSuccessorFace t label hlabel))
    ⟨?_, ?_⟩).symm
  · intro e e' h
    simpa only [hrank e, hrank e'] using
      (physicalSuccessorFace_outgoing_eq_iff t label hlabel (rank e) (rank e')).mp h
  · intro q
    obtain ⟨i, rfl⟩ := physicalSuccessorFace_outgoing_surjective t label hlabel q
    exact ⟨physicalContourUnderlyingEdge t i, (physicalSuccessorFace_outgoing_eq_iff
      t label hlabel _ _).mpr (hrank _)⟩

theorem physicalSuccessorFaceEquivOriginalEdge_outgoing (i : PhysicalContourRank t) :
    physicalSuccessorFaceEquivOriginalEdge t label hlabel ⟦(i, false)⟧ =
      physicalContourUnderlyingEdge t i := by
  apply (physicalSuccessorFaceEquivOriginalEdge t label hlabel).symm.injective
  simp only [Equiv.symm_apply_apply]
  apply (physicalSuccessorFace_outgoing_eq_iff t label hlabel _ _).mpr
  exact (Function.rightInverse_surjInv (physicalContourUnderlyingEdge_surjective t) _).symm

private theorem physicalSuccessorVertex_sameCycle_iff (d e : D) :
    ((C).vertexRotation P).SameCycle d e ↔ (C).dartVertex d = (C).dartVertex e :=
  (sameCycle_iff_iterate _ d e).trans
    (physicalSuccessorVertexRotation_orbit_iff_vertex t label hlabel d e)

/-- Identify each vertex orbit with its endpoint in the original tree
or the added distinguished point. -/
noncomputable def physicalSuccessorVertexEquiv :
    PhysicalSuccessorVertex t label hlabel ≃ Option (Vertex (.inl t)) := by
  classical
  exact Equiv.ofBijective
    (Quotient.lift (C).dartVertex (fun d e h =>
      (physicalSuccessorVertex_sameCycle_iff t label hlabel d e).mp h)) (by
    constructor
    · intro q q'
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      obtain ⟨e, rfl⟩ := Quotient.exists_rep q'
      intro he
      exact Quotient.sound ((physicalSuccessorVertex_sameCycle_iff t label hlabel d e).mpr he)
    · rintro (_ | v)
      · have hdeg := (C).distinguished_degree_pos
        change 0 < Fintype.card ((C).IncidentDart none) at hdeg
        obtain ⟨d⟩ := Fintype.card_pos_iff.mp hdeg
        exact ⟨⟦d.val⟧, d.property⟩
      · obtain ⟨i, rfl⟩ := (C).visits v
        exact ⟨⟦(i, false)⟧, rfl⟩)

@[simp] theorem physicalSuccessorVertexEquiv_mk (d : D) :
    physicalSuccessorVertexEquiv t label hlabel ⟦d⟧ = (C).dartVertex d :=
  rfl

private theorem dartFlip_sameCycle_iff (d e : D) :
    (dartFlip : Equiv.Perm D).SameCycle d e ↔ d.1 = e.1 := by
  rw [sameCycle_iff_iterate]
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih
  · rintro h
    rcases d with ⟨i, a⟩
    rcases e with ⟨j, b⟩
    change i = j at h
    subst j
    cases a <;> cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

/-- The two darts of a successor edge have the same original outgoing visit. -/
noncomputable def physicalSuccessorEdgeEquivVisit (t : FiniteTree) :
    PhysicalSuccessorEdge t ≃ PhysicalContourRank t :=
  Equiv.ofBijective (Quotient.lift Prod.fst (fun d e h => (dartFlip_sameCycle_iff t d e).mp h)) (by
    constructor
    · intro q q'
      obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      obtain ⟨e, rfl⟩ := Quotient.exists_rep q'
      intro he
      exact Quotient.sound ((dartFlip_sameCycle_iff t d e).mpr he)
    · intro i
      exact ⟨⟦(i, false)⟧, rfl⟩)

@[simp] theorem physicalSuccessorEdgeEquivVisit_mk (d : D) :
    physicalSuccessorEdgeEquivVisit t ⟦d⟧ = d.1 :=
  rfl

/-- The underlying successor graph is connected via the distinguished point. -/
theorem physicalSuccessorGraph_connected : (C).contour.successorGraph.Connected := by
  have hreach (x : Option (Vertex (.inl t))) : (C).contour.successorGraph.Reachable x none := by
    cases x with
    | none => exact SimpleGraph.Reachable.refl _
    | some v =>
      apply SimpleGraph.Reachable.of_dist_ne_zero
      intro h
      have he := (C).contour.successorGraph_dist_point v
      have hlo := (C).contour.minimum_le v
      rw [h, Nat.cast_zero] at he
      change (C).contour.minimum ≤ (C).label v at hlo
      change 0 = (C).label v - (C).contour.minimum + 1 at he
      omega
  exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩

/-- The two moves in the original successor dart map are rotation around
the current endpoint and passage across its unoriented edge. -/
def physicalSuccessorDartStep (d e : D) : Prop :=
  e = (C).vertexRotation P d ∨ e = dartFlip d

private theorem physicalSuccessor_rotate_to (d e : D) (h : (C).dartVertex d = (C).dartVertex e) :
    Relation.ReflTransGen (physicalSuccessorDartStep t label hlabel) d e := by
  obtain ⟨k, rfl⟩ := (physicalSuccessorVertexRotation_orbit_iff_vertex t label hlabel d e).mpr h
  clear h
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (Or.inl rfl)

private theorem physicalSuccessor_liftWalk {x y : Option (Vertex (.inl t))}
    (p : (C).contour.successorGraph.Walk x y) :
    ∀ d e : D, (C).dartVertex d = x → (C).dartVertex e = y →
      Relation.ReflTransGen (physicalSuccessorDartStep t label hlabel) d e := by
  induction p with
  | nil =>
    intro d e hd he
    exact physicalSuccessor_rotate_to t label hlabel d e (hd.trans he.symm)
  | cons h _ ih =>
    intro d e hd he
    obtain ⟨a, ha, hflip⟩ := ((C).adjacent_iff_exists_dart _ _).mp h
    exact ((physicalSuccessor_rotate_to t label hlabel d a (hd.trans ha.symm)).tail
      (Or.inr rfl)).trans (ih (dartFlip a) e hflip he)

/-- The actual rotation and edge flip act transitively on the successor darts. -/
theorem physicalSuccessor_dart_transitive (d e : D) :
    Relation.ReflTransGen (physicalSuccessorDartStep t label hlabel) d e := by
  obtain ⟨p⟩ := physicalSuccessorGraph_connected t label hlabel
    ((C).dartVertex d) ((C).dartVertex e)
  exact physicalSuccessor_liftWalk t label hlabel p d e rfl rfl


/-- Euler's formula for the cells of the actual pointed successor map. -/
theorem physicalSuccessor_euler :
    Nat.card (PhysicalSuccessorVertex t label hlabel) +
        Nat.card (PhysicalSuccessorFace t label hlabel) =
      Nat.card (PhysicalSuccessorEdge t) + 2 := by
  have : Finite (Edge (.inl t)) :=
    Finite.of_surjective _ (physicalContourUnderlyingEdge_surjective t)
  let _ : Fintype (Edge (.inl t)) := Fintype.ofFinite _
  have hcard (V : Type) [Fintype V] : Nat.card (Option V) = Nat.card V + 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option]
  have hOriginal := Nat.card_congr (physicalOriginalVertexEquivOptionEdge t)
  rw [hcard, VertexRoot.actualFiniteVertex_card] at hOriginal
  rw [Nat.card_congr (physicalSuccessorVertexEquiv t label hlabel),
    Nat.card_congr (physicalSuccessorFaceEquivOriginalEdge t label hlabel),
    Nat.card_congr (physicalSuccessorEdgeEquivVisit t), hcard,
    VertexRoot.actualFiniteVertex_card, Nat.card_fin, finiteContourEdgeVisits_length]
  have hpos := t.1.numLeaves_pos
  omega

end WP.V5.Brownian.BC
