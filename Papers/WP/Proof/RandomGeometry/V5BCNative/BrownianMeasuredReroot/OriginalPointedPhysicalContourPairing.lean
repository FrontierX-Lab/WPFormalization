import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFaceOrbits
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitEndpoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourWindowVertices

/-! The native finite angle tree canonically pairs the two directed
visits of each original edge. The labelled contour used for the
successor map has the actual original vertices and edge adjacency. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.MeasuredReroot

/-- Rank in the original ordered physical contour, including the old
root's incoming edge. -/
abbrev PhysicalContourRank (t : FiniteTree) := Fin (finiteContourEdgeVisits t).length

def physicalContourVisit (t : FiniteTree) (i : PhysicalContourRank t) : List Bool × Bool :=
  (finiteContourEdgeVisits t).get i

private theorem physicalContour_length_pos (t : FiniteTree) :
    0 < (finiteContourEdgeVisits t).length := by
  rw [finiteContourEdgeVisits_length]
  have h := t.1.numLeaves_pos
  omega

private theorem finiteDirectedVisit_mem_iff (t : FiniteTree) (p : List Bool) (d : Bool) :
    (p, d) ∈ finiteContourEdgeVisits t ↔ ValidAddress (.inl t) p := by
  classical
  have hfilter : (p, d) ∈ finiteContourEdgeVisits t ↔
      (p, d) ∈ (finiteContourEdgeVisits t).filter (fun q => decide (q.1 = p)) := by
    simp only [List.mem_filter, decide_true, and_true]
  rw [hfilter, finiteContourEdgeVisits_filter_actual_edge]
  by_cases hp : ValidAddress (.inl t) p <;> cases d <;> simp [hp]

theorem physicalContourVisit_valid (t : FiniteTree) (i : PhysicalContourRank t) :
    ValidAddress (.inl t) (physicalContourVisit t i).1 := by
  have hm : physicalContourVisit t i ∈ finiteContourEdgeVisits t := List.get_mem _ _
  rcases hq : physicalContourVisit t i with ⟨p, d⟩
  exact (finiteDirectedVisit_mem_iff t p d).mp (hq ▸ hm)

private theorem physicalContourVisit_injective (t : FiniteTree) :
    Function.Injective (physicalContourVisit t) := by
  have hn : (finiteContourEdgeVisits t).Nodup := contourEdgeVisits_nodup _
  intro i j h
  apply Fin.ext
  have hi := hn.idxOf_getElem i.val i.isLt
  have hj := hn.idxOf_getElem j.val j.isLt
  change (finiteContourEdgeVisits t).idxOf (physicalContourVisit t i) = i.val at hi
  change (finiteContourEdgeVisits t).idxOf (physicalContourVisit t j) = j.val at hj
  rw [h, hj] at hi
  exact hi.symm

private def oppositeDirectedVisit (q : List Bool × Bool) : List Bool × Bool := (q.1, !q.2)

private def physicalOppositeVisitRank (t : FiniteTree) (i : PhysicalContourRank t) :
    PhysicalContourRank t :=
  let q := physicalContourVisit t i
  ⟨(finiteContourEdgeVisits t).idxOf (oppositeDirectedVisit q),
    List.idxOf_lt_length_of_mem ((finiteDirectedVisit_mem_iff t q.1 (!q.2)).mpr
      (physicalContourVisit_valid t i))⟩

private theorem physicalContourVisit_oppositeRank (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourVisit t (physicalOppositeVisitRank t i) =
      oppositeDirectedVisit (physicalContourVisit t i) := by
  let l := finiteContourEdgeVisits t
  let q := oppositeDirectedVisit (physicalContourVisit t i)
  have hi : l.idxOf q < l.length := (physicalOppositeVisitRank t i).isLt
  change l[l.idxOf q]'hi = q
  exact List.getElem_idxOf _

theorem physicalOppositeVisitRank_involutive (t : FiniteTree) :
    Function.Involutive (physicalOppositeVisitRank t) := by
  intro i
  apply physicalContourVisit_injective t
  rw [physicalContourVisit_oppositeRank, physicalContourVisit_oppositeRank]
  rcases physicalContourVisit t i with ⟨p, d⟩
  cases d <;> rfl

/-- Pair the two directed visits of an actual edge in the same contour
list by its original address. -/
def physicalContourEdgeFlip (t : FiniteTree) : Equiv.Perm (PhysicalContourRank t) :=
  (physicalOppositeVisitRank_involutive t).toPerm (physicalOppositeVisitRank t)

theorem physicalContourEdgeFlip_ne_self (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourEdgeFlip t i ≠ i := by
  intro hi
  change physicalOppositeVisitRank t i = i at hi
  have he := physicalContourVisit_oppositeRank t i
  rw [hi] at he
  have hd : (physicalContourVisit t i).2 = !(physicalContourVisit t i).2 :=
    congrArg Prod.snd he
  cases hb : (physicalContourVisit t i).2 <;> simp [hb] at hd

theorem physicalContourEdgeFlip_visit (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourVisit t (physicalContourEdgeFlip t i) =
      ((physicalContourVisit t i).1, !(physicalContourVisit t i).2) :=
  physicalContourVisit_oppositeRank t i

theorem physicalContourEdgeFlip_iff (t : FiniteTree) (i j : PhysicalContourRank t) :
    physicalContourEdgeFlip t i = j ↔
      (physicalContourVisit t j).1 = (physicalContourVisit t i).1 ∧
        (physicalContourVisit t j).2 = !(physicalContourVisit t i).2 := by
  constructor
  · rintro rfl
    rw [physicalContourEdgeFlip_visit]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hp, hd⟩
    apply physicalContourVisit_injective t
    rw [physicalContourEdgeFlip_visit]
    exact (Prod.ext hp hd : physicalContourVisit t j =
      ((physicalContourVisit t i).1, !(physicalContourVisit t i).2)).symm

private theorem physical_address_pair (t : FiniteTree) (p : List Bool)
    (hp : ValidAddress (.inl t) p) :
    ∃ (v w : Vertex (.inl t)) (j : Fin 3),
      v.val = contourVisitStart (p, true) ∧ w.val = contourVisitEnd (p, true) ∧
        AdjacentSides (.inl t) v j w 0 := by
  cases p using List.reverseRecOn with
  | nil =>
      exact ⟨rootVertex _, addressVertex _ [] hp, 0, rfl, rfl, rfl, [], rfl,
        .inl ⟨rfl, rfl, rfl⟩⟩
  | append_singleton p b =>
      have hv := (finiteContourAddresses_iff t (p ++ [b])).mpr hp
      have hPrefix : p <+: p ++ [b] := ⟨[b], rfl⟩
      have hp' := (finiteContourAddresses_iff t p).mp (contourAddresses_prefix hPrefix hv)
      have hstart : contourVisitStart (p ++ [b], true) = some p := by
        cases p with
        | nil => rfl
        | cons a q =>
            change some (((a :: q) ++ [b]).dropLast) = some (a :: q)
            rw [List.dropLast_concat]
      exact ⟨addressVertex _ p hp', addressVertex _ (p ++ [b]) hp, if b then 2 else 1,
        hstart.symm, rfl, rfl, p ++ [b], rfl, .inr ⟨p, b, rfl, rfl, rfl⟩⟩

private theorem physical_visit_endpoints (t : FiniteTree) (q : List Bool × Bool)
    (hq : ValidAddress (.inl t) q.1) :
    ∃ v w : Vertex (.inl t), v.val = contourVisitStart q ∧ w.val = contourVisitEnd q ∧
      contourNeighbors (.inl t) v w := by
  rcases q with ⟨p, d⟩
  obtain ⟨v, w, j, hv, hw, hside⟩ := physical_address_pair t p hq
  cases d
  · exact ⟨w, v, hw, hv, j, 0, .inr hside⟩
  · exact ⟨v, w, hv, hw, j, 0, .inl hside⟩

/-- The actual start vertex in the original gluing carrier. -/
def physicalContourStartVertex (t : FiniteTree) (i : PhysicalContourRank t) : Vertex (.inl t) :=
  ⟨contourVisitStart (physicalContourVisit t i), by
    obtain ⟨v, _, hv, _, _⟩ := physical_visit_endpoints t _ (physicalContourVisit_valid t i)
    rw [← hv]
    exact v.property⟩

/-- The actual end vertex in the original gluing carrier. -/
def physicalContourEndVertex (t : FiniteTree) (i : PhysicalContourRank t) : Vertex (.inl t) :=
  ⟨contourVisitEnd (physicalContourVisit t i), by
    obtain ⟨_, w, _, hw, _⟩ := physical_visit_endpoints t _ (physicalContourVisit_valid t i)
    rw [← hw]
    exact w.property⟩

theorem physicalContourVisit_actual_adjacency (t : FiniteTree) (i : PhysicalContourRank t) :
    contourNeighbors (.inl t) (physicalContourStartVertex t i) (physicalContourEndVertex t i) := by
  obtain ⟨v, w, hv, hw, hn⟩ := physical_visit_endpoints t _ (physicalContourVisit_valid t i)
  rw [← show v = physicalContourStartVertex t i from Subtype.ext hv,
    ← show w = physicalContourEndVertex t i from Subtype.ext hw]
  exact hn

theorem physicalContourEdgeFlip_start_eq_end (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourStartVertex t (physicalContourEdgeFlip t i) = physicalContourEndVertex t i := by
  apply Subtype.ext
  change contourVisitStart (physicalContourVisit t (physicalContourEdgeFlip t i)) =
    contourVisitEnd (physicalContourVisit t i)
  rw [physicalContourEdgeFlip_visit]
  rcases physicalContourVisit t i with ⟨p, d⟩
  cases d <;> rfl

private theorem physicalContourVisit_first (t : FiniteTree) :
    physicalContourVisit t ⟨0, physicalContour_length_pos t⟩ = ([], true) := by
  have h := (contourEdgeVisits_head_last (decode t.1 t.2)).1
  change (finiteContourEdgeVisits t).head? = some ([], true) at h
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (physicalContour_length_pos t)] at h
  exact Option.some.inj h

private theorem physicalContourVisit_last (t : FiniteTree) (i : PhysicalContourRank t)
    (hi : i.val + 1 = (finiteContourEdgeVisits t).length) :
    physicalContourVisit t i = ([], false) := by
  have h := (contourEdgeVisits_head_last (decode t.1 t.2)).2
  change (finiteContourEdgeVisits t).getLast? = some ([], false) at h
  have hi' : (finiteContourEdgeVisits t).length - 1 = i.val := by omega
  rw [List.getLast?_eq_getElem?, hi', List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

def physicalContourNext (t : FiniteTree) (i : PhysicalContourRank t) : PhysicalContourRank t :=
  ⟨(i.val + 1) % (finiteContourEdgeVisits t).length, Nat.mod_lt _ (physicalContour_length_pos t)⟩

/-- Native consecutive visits meet at the same original vertex,
including the last return to the first old-root departure. -/
theorem physicalContourNext_start_eq_end (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourStartVertex t (physicalContourNext t i) = physicalContourEndVertex t i := by
  apply Subtype.ext
  change contourVisitStart (physicalContourVisit t (physicalContourNext t i)) =
    contourVisitEnd (physicalContourVisit t i)
  by_cases hi : i.val + 1 < (finiteContourEdgeVisits t).length
  · have hn : physicalContourNext t i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hn]
    have hChain := contourEdgeVisits_isChain (decode t.1 t.2)
    change (finiteContourEdgeVisits t).IsChain contourVisitsJoin at hChain
    exact (List.isChain_iff_getElem.mp hChain i.val hi).symm
  · have hlast : i.val + 1 = (finiteContourEdgeVisits t).length := by have h := i.isLt; omega
    have hn : physicalContourNext t i = ⟨0, physicalContour_length_pos t⟩ :=
      Fin.ext (by change (i.val + 1) % (finiteContourEdgeVisits t).length = 0; rw [hlast, Nat.mod_self])
    rw [hn, physicalContourVisit_first, physicalContourVisit_last t i hlast]
    rfl

theorem physicalContourStartVertex_surjective (t : FiniteTree) :
    Function.Surjective (physicalContourStartVertex t) := by
  rintro ⟨p, hp⟩
  cases p with
  | none =>
      refine ⟨⟨0, physicalContour_length_pos t⟩, Subtype.ext ?_⟩
      change contourVisitStart (physicalContourVisit t ⟨0, physicalContour_length_pos t⟩) = none
      rw [physicalContourVisit_first]
      rfl
  | some p =>
      have hm := (finiteDirectedVisit_mem_iff t p false).mpr hp
      let i : PhysicalContourRank t := ⟨(finiteContourEdgeVisits t).idxOf (p, false),
        List.idxOf_lt_length_of_mem hm⟩
      have he : physicalContourVisit t i = (p, false) := List.getElem_idxOf _
      refine ⟨i, Subtype.ext ?_⟩
      change contourVisitStart (physicalContourVisit t i) = some p
      rw [he]
      rfl

/-- Put integer labels on the actual original finite contour whenever
they satisfy the unit step bound along its actual tree edges. -/
def physicalFiniteLabelledContour (t : FiniteTree) (label : Vertex (.inl t) → ℤ)
    (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1) :
    FiniteLabelledContour (Vertex (.inl t)) (finiteContourEdgeVisits t).length where
  size_pos := physicalContour_length_pos t
  vertex := physicalContourStartVertex t
  visits := physicalContourStartVertex_surjective t
  label := label
  label_step i := by
    change label (physicalContourStartVertex t i) ≤ label (physicalContourStartVertex t (physicalContourNext t i)) + 1
    rw [physicalContourNext_start_eq_end]
    exact hlabel _ _ (physicalContourVisit_actual_adjacency t i)

/-- The original opposite-corner pairing for the successor map comes
from the two directed occurrences of each actual finite tree edge. -/
def physicalOppositeCornerPairing (t : FiniteTree) (label : Vertex (.inl t) → ℤ)
    (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1) :
    (physicalFiniteLabelledContour t label hlabel).OppositeCornerPairing where
  flip := physicalContourEdgeFlip t
  involutive := physicalOppositeVisitRank_involutive t
  flip_ne_self := physicalContourEdgeFlip_ne_self t
  start_at_reverse i := by
    change physicalContourStartVertex t (physicalContourEdgeFlip t i) =
      physicalContourStartVertex t (physicalContourNext t i)
    rw [physicalContourEdgeFlip_start_eq_end, physicalContourNext_start_eq_end]

/-- The face permutation on the actual finite tree's successor darts
has exact period four, with the original contour edge pairing. -/
theorem physicalContour_facePermutation_exact_four (t : FiniteTree) (label : Vertex (.inl t) → ℤ)
    (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1)
    (d : FiniteLabelledContour.Dart (finiteContourEdgeVisits t).length) :
    let f : FiniteLabelledContour.Dart (finiteContourEdgeVisits t).length →
      FiniteLabelledContour.Dart (finiteContourEdgeVisits t).length :=
      (physicalFiniteLabelledContour t label hlabel).facePermutation (physicalOppositeCornerPairing t label hlabel)
    (f^[4]) d = d ∧ ∀ k, 0 < k → k < 4 → (f^[k]) d ≠ d :=
  (physicalFiniteLabelledContour t label hlabel).facePermutation_exact_four
    (physicalOppositeCornerPairing t label hlabel) d

end WP.V5.Brownian.BC
