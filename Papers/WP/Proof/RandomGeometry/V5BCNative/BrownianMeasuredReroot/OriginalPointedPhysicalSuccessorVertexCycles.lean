import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedPhysicalVertexCycles

/-! The actual successor-dart rotation has exactly one orbit per
vertex. At real vertices the original native corner cycle links the
nonempty ordered dart blocks. The added vertex is one sorted cycle. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

private theorem blockRotation_iterate_index {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (i : I) (k : ℕ) (hk : k < extra i + 1) :
    ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[k]) ⟨i, 0⟩ =
      ⟨i, ⟨k, hk⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k < extra i + 1 := by omega
      have hInner : k < extra i := by omega
      rw [Function.iterate_succ_apply', ih hk']
      exact blockRotation_apply_inner turn extra i ⟨k, hk'⟩ hInner

private theorem blockRotation_iterate_to_next_head {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (i : I) (j : Fin (extra i + 1)) :
    ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[extra i + 1 - j.val])
      ⟨i, j⟩ = ⟨turn i, 0⟩ := by
  have hstart := blockRotation_iterate_index turn extra i j.val j.isLt
  have hsum : extra i + 1 - j.val + j.val = extra i + 1 := by have := j.isLt; omega
  rw [← hstart, ← Function.iterate_add_apply, hsum, Function.iterate_succ_apply']
  rw [blockRotation_iterate_index turn extra i (extra i) (by omega)]
  exact blockRotation_apply_last turn extra i

private theorem blockRotation_iterate_between_heads {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (i : I) (m : ℕ) :
    ∃ k, ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[k]) ⟨i, 0⟩ =
      ⟨((turn : I → I)^[m]) i, 0⟩ := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      let j := ((turn : I → I)^[m]) i
      refine ⟨(extra j + 1 - ((0 : Fin (extra j + 1))).val) + k, ?_⟩
      rw [Function.iterate_add_apply, hk, Function.iterate_succ_apply']
      exact blockRotation_iterate_to_next_head turn extra j 0

private theorem blockRotation_reaches_every_index {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (h : ∀ a b : I, ∃ k, ((turn : I → I)^[k]) a = b)
    (a b : Σ i, Fin (extra i + 1)) :
    ∃ k, ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[k]) a = b := by
  rcases a with ⟨i, r⟩
  rcases b with ⟨j, s⟩
  obtain ⟨m, hm⟩ := h (turn i) j
  obtain ⟨k, hk⟩ := blockRotation_iterate_between_heads turn extra (turn i) m
  refine ⟨s.val + (k + (extra i + 1 - r.val)), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply,
    blockRotation_iterate_to_next_head, hk, hm]
  exact blockRotation_iterate_index turn extra j s.val s.isLt

private theorem finRotate_reaches_every_index {m : ℕ} (i j : Fin m) :
    ∃ k, ((finRotate m : Fin m → Fin m)^[k]) i = j := by
  let _ : NeZero m := i.neZero
  let k := j - i
  refine ⟨k.val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate]
  change i + (j - i) = j
  rw [add_comm i, sub_add_cancel]

private theorem physicalSuccessor_rotateVertexFiber_reaches_every_dart (t : FiniteTree)
    (label : Vertex (.inl t) → ℤ)
    (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1)
    (v : Option (Vertex (.inl t))) :
    let c := physicalFiniteLabelledContour t label hlabel
    let pairing := physicalOppositeCornerPairing t label hlabel
    ∀ d e : c.IncidentDart v, ∃ k,
      ((c.rotateVertexFiber pairing v : c.IncidentDart v → _)^[k]) d = e := by
  let c := physicalFiniteLabelledContour t label hlabel
  let pairing := physicalOppositeCornerPairing t label hlabel
  change ∀ d e : c.IncidentDart v, ∃ k,
    ((c.rotateVertexFiber pairing v : c.IncidentDart v → _)^[k]) d = e
  cases v with
  | none =>
      intro d e
      let index := c.distinguishedIndex.symm
      let turn : c.IncidentDart none → c.IncidentDart none := c.rotateVertexFiber pairing none
      have hs : Function.Semiconj index turn (finRotate _) := by
        intro x
        change c.distinguishedIndex.symm (c.distinguishedIndex (finRotate _ (index x))) = _
        rw [Equiv.symm_apply_apply]
      obtain ⟨k, hk⟩ := finRotate_reaches_every_index (index d) (index e)
      exact ⟨k, index.injective ((hs.iterate_right k d).trans hk)⟩
  | some v =>
      intro d e
      let original := pairing.turnAtVertex c v
      have ha : ∀ a b, ∃ k, ((original : {i // c.vertex i = v} → _)^[k]) a = b := by
        intro a b
        have hs : Function.Semiconj Subtype.val original (physicalContourCornerTurn t) := fun _ => rfl
        obtain ⟨k, _, hk⟩ := (physicalContourCornerTurn_orbit_iff_vertex t a.val b.val).mpr
          (a.property.trans b.property.symm)
        exact ⟨k, Subtype.ext ((hs.iterate_right k a).trans hk)⟩
      let index := c.realVertexIndices v
      let turn : c.IncidentDart (some v) → c.IncidentDart (some v) := c.rotateVertexFiber pairing (some v)
      have hs : Function.Semiconj index turn (blockRotation original (fun i => c.incomingCount i.val)) :=
        c.rotateVertexFiber_realIndices pairing v
      obtain ⟨k, hk⟩ := blockRotation_reaches_every_index original (fun i => c.incomingCount i.val)
        ha (index d) (index e)
      exact ⟨k, index.injective ((hs.iterate_right k d).trans hk)⟩

/-- The actual finite successor map's vertex rotation has the same
dart orbits as the endpoint fibers on the original physical tree plus
the added distinguished point. -/
theorem physicalSuccessorVertexRotation_orbit_iff_vertex (t : FiniteTree)
    (label : Vertex (.inl t) → ℤ)
    (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1)
    (d e : Dart (finiteContourEdgeVisits t).length) :
    let c := physicalFiniteLabelledContour t label hlabel
    let pairing := physicalOppositeCornerPairing t label hlabel
    (∃ k, ((c.vertexRotation pairing : Dart (finiteContourEdgeVisits t).length → _)^[k]) d = e) ↔
      c.dartVertex d = c.dartVertex e := by
  let c := physicalFiniteLabelledContour t label hlabel
  let pairing := physicalOppositeCornerPairing t label hlabel
  let rotate : Dart (finiteContourEdgeVisits t).length → _ := c.vertexRotation pairing
  constructor
  · rintro ⟨k, rfl⟩
    symm
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', c.vertexRotation_preserves_vertex, ih]
  · intro hv
    let v := c.dartVertex d
    let a : c.IncidentDart v := ⟨d, rfl⟩
    let b : c.IncidentDart v := ⟨e, hv.symm⟩
    have hs : Function.Semiconj Subtype.val (c.rotateVertexFiber pairing v) rotate :=
      fun x => (c.vertexRotation_apply_of_fiber pairing x).symm
    obtain ⟨k, hk⟩ := physicalSuccessor_rotateVertexFiber_reaches_every_dart t label hlabel v a b
    exact ⟨k, ((hs.iterate_right k a).symm).trans (congrArg Subtype.val hk)⟩

end WP.V5.Brownian.BC
