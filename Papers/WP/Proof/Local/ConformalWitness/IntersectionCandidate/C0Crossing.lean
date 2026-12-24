import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Actual C0 local transversality, independent of orientation, smoothness,
chosen surface atlas or any genus/screen/law predicate. -/

noncomputable section
open Set

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.External.ShortLoopStraighteningGeometry

/-- A genuine local surface chart takes the WHOLE two local trace sets to the
two coordinate axes. This is C0 transversality, not just a singleton meeting. -/
def CrossAt {X : Type*} [TopologicalSpace X] (C D : Set X) (p : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
    p ∈ e.source ∧ e p = (0, 0) ∧
    ∀ x ∈ e.source, (x ∈ C ↔ (e x).2 = 0) ∧ (x ∈ D ↔ (e x).1 = 0)

/-- One actual transverse intersection of the ENTIRE original traces.
No Borel or occurrence assertion is implied by this definition. -/
def SingleCrossing {X : Type*} [TopologicalSpace X] (f g : ClosedLoop X) : Prop :=
  ∃ p : X, f.trace ∩ g.trace = {p} ∧ CrossAt f.trace g.trace p

end WP.V5.Local.ConformalWitness.IntersectionCandidate
