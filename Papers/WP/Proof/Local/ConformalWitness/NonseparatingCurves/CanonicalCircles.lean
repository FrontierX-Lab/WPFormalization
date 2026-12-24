import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.AmbientTransport
import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.ProjectedCircles
import Papers.WP.Proof.Topology.CanonicalOrientableNativeGraph

/-! Literal canonical handle arcs close to genuine embedded circles.
No ambient essentiality or geodesic realization statement is a premise. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.NonseparatingCurves

open WP.Topology.CanonicalOrientableEuler WP.Topology.CanonicalOrientableBoundary
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.BasedLoops

/-- Exhaust the ACTUAL unit interval, without deleting endpoint cases. -/
theorem interval_interior_or_endpoints (t : unitInterval) :
    (0 < (t : ℝ) ∧ (t : ℝ) < 1) ∨ (t = 0 ∨ t = 1) := by
  rcases lt_or_eq_of_le t.property.1 with h0 | h0
  · rcases lt_or_eq_of_le t.property.2 with h1 | h1
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inr (Subtype.ext h1))
  · exact Or.inr (Or.inl (Subtype.ext h0.symm))

theorem arc_endpoint_mem_vertex (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
    arc p b e t ∈ range (vertex p b hvalid) := by
  rcases ht with rfl | rfl
  · exact ⟨start e, (arc_start p b hvalid e).symm⟩
  · exact ⟨finish e, (arc_finish p b hvalid e).symm⟩

/-- Stock graph interior fibers and actual vertices give the complete self
endpoint fibers, rather than postulating an embedded-loop criterion. -/
theorem canonical_arc_fibers (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (s t : unitInterval) (he : arc p b e s = arc p b e t) :
    EndpointFiber s t := by
  rcases interval_interior_or_endpoints t with ht | ht
  · exact Or.inl (arc_fibers p b hvalid e e s t ht.1 ht.2 he).2
  · rcases interval_interior_or_endpoints s with hs | hs
    · exact False.elim ((arc_avoids_vertex p b hvalid e s hs.1 hs.2)
        (he ▸ arc_endpoint_mem_vertex p b hvalid e t ht))
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [EndpointFiber]

/-- Distinct ORIGINAL edges meet only at their true endpoint values. -/
theorem canonical_distinct_arc_endpoints (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    {e f : Edge p b} (hne : e ≠ f) (s t : unitInterval)
    (he : arc p b e s = arc p b f t) : (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  have ht : t = 0 ∨ t = 1 := by
    rcases interval_interior_or_endpoints t with ht | ht
    · exact False.elim (hne (arc_fibers p b hvalid e f s t ht.1 ht.2 he).1)
    · exact ht
  have hs : s = 0 ∨ s = 1 := by
    rcases interval_interior_or_endpoints s with hs | hs
    · exact False.elim (hne (arc_fibers p b hvalid f e t s hs.1 hs.2 he.symm).1.symm)
    · exact hs
  exact ⟨hs, ht⟩

/-- Close an actual canonical loop edge, preserving EVERY original parameter. -/
def loopOfArc (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (e : Edge p b)
    (hloop : start e = finish e) : ClosedLoop (Model p b) where
  map := ⟨arc p b e, arc_continuous p b e⟩
  closed := (arc_start p b hvalid e).trans
    ((congrArg (vertex p b hvalid) hloop).trans (arc_finish p b hvalid e).symm)

@[simp] theorem loopOfArc_parameter (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (hloop : start e = finish e) (t : unitInterval) :
    (loopOfArc p b hvalid e hloop).circleMap (Quot.mk loopCircleEndpoint t) = arc p b e t := rfl

theorem loopOfArc_circle_injective (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (hloop : start e = finish e) :
    Function.Injective (loopOfArc p b hvalid e hloop).circleMap := by
  intro x y
  induction x using Quot.ind with
  | _ s =>
    induction y using Quot.ind with
    | _ t =>
      intro he
      change arc p b e s = arc p b e t at he
      apply (loop_parameter_eq_iff s t).mpr
      rcases canonical_arc_fibers p b hvalid e s t he with h | ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (Prod.ext hs ht))
      · exact Or.inr (Or.inr (Prod.ext hs ht))

theorem loopOfArc_circle_isEmbedding (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (hloop : start e = finish e) :
    IsEmbedding (loopOfArc p b hvalid e hloop).circleMap := by
  let := orientable_quotient_t2 p b hvalid
  exact ((loopOfArc p b hvalid e hloop).circleMap.continuous.isClosedEmbedding
    (loopOfArc_circle_injective p b hvalid e hloop)).isEmbedding

/-- Literal a0/b0 of the ORIGINAL genus1 boundary1 polygon model. -/
def loopA : ClosedLoop (Model 1 1) := loopOfArc 1 1 (Or.inl le_rfl) (.a 0) rfl

def loopB : ClosedLoop (Model 1 1) := loopOfArc 1 1 (Or.inl le_rfl) (.b 0) rfl

theorem loopA_isEmbedding : IsEmbedding loopA.circleMap :=
  loopOfArc_circle_isEmbedding 1 1 (Or.inl le_rfl) (.a 0) rfl

theorem loopB_isEmbedding : IsEmbedding loopB.circleMap :=
  loopOfArc_circle_isEmbedding 1 1 (Or.inl le_rfl) (.b 0) rfl

/-- Complete one-point intersection of the ACTUAL two canonical circles. -/
theorem loopA_loopB_only_root (x y : LoopCircle)
    (he : loopA.circleMap x = loopB.circleMap y) :
    x = Quot.mk loopCircleEndpoint 0 ∧ y = Quot.mk loopCircleEndpoint 0 := by
  induction x using Quot.ind with
  | _ s =>
    induction y using Quot.ind with
    | _ t =>
      change arc 1 1 (.a 0) s = arc 1 1 (.b 0) t at he
      have hne : (.a (0 : Fin 1) : Edge 1 1) ≠ .b 0 := by
        intro h
        cases h
      have h := canonical_distinct_arc_endpoints 1 1 (Or.inl le_rfl) hne s t he
      exact ⟨(loop_parameter_root_iff s).mpr h.1, (loop_parameter_root_iff t).mpr h.2⟩

end WP.V5.Local.ConformalWitness.NonseparatingCurves
