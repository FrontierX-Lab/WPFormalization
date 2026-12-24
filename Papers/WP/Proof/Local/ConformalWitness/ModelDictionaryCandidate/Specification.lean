import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.C0Crossing
import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.CanonicalCircles
import Papers.WP.Proof.Topology.StandardOrientableModel

/-! UNINHABITED ordinary standard-model candidates. There is no theorem
inhabiting them, no sorry, and no actual K/Γ, carrier or probabilistic claim. -/

noncomputable section
open Set

namespace WP.V5.Local.ConformalWitness.ModelDictionaryCandidate

open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableEuler
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.External.ShortLoopStraighteningGeometry

/-- Ordinary planar parity on literal standard models, including the genuine
sphere at b=0. Both actual C0 simple loops avoid the original free boundary.
No actual native cut or numerical/probabilistic genus condition is an input. -/
def GenusZeroParityTarget : Prop :=
  ∀ (b : ℕ) (f g : ClosedLoop (WP.Topology.StandardOrientable.model 0 b)),
    f.Simple → g.Simple →
    (∀ t, f.map t ∉ WP.Topology.StandardOrientable.boundary 0 b) → (∀ t, g.map t ∉ WP.Topology.StandardOrientable.boundary 0 b) →
    ¬ SingleCrossing f g

/-- ONLY literal static first handle arcs in the existing canonical polygon
quotient. All parameters, endpoint vertex and original positive genus index
are fixed by the stock word; no actual embedding, model selection or screen
is prior. This extends the OLD static(1,1) TYPE only as a new review candidate. -/
def StandardFirstHandleCrossingTarget : Prop :=
  ∀ (p b : ℕ) (hp : 0 < p),
    CrossAt (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl).trace
      (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl).trace
      (vertex p b (Or.inl hp) none)

/-- Proposed exact ordinary scope, deliberately UNINHABITED. -/
def ClassicalModelDictionaryTarget : Prop :=
  GenusZeroParityTarget ∧ StandardFirstHandleCrossingTarget

end WP.V5.Local.ConformalWitness.ModelDictionaryCandidate
