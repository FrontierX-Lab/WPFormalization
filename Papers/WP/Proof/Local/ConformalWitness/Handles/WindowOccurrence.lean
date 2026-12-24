import Papers.WP.Proof.Local.ConformalWitness.Handles.Geometry

/-! Literal compact positive-genus geometric occurrence in the original
quotient is equivalent to occurrence in some true finite-window compact model.
This is a topological recognition theorem, not a Borel or probability claim. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.Handles

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.Compact
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Topology.StandardOrientable

/-- An actual compact subset with a geometric positive-genus standard-pair
representation. This is an occurrence predicate, not a numerical genus or a
probability-based definition of planar surfaces. -/
def compactPositivePiece (X : Type) [TopologicalSpace X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∃ B : Set K, ∃ p b : ℕ,
    0 < p ∧ Nonempty (PairModel K B p b)

/-- The same concrete occurrence predicate inside the finite actual
FULL-window gluing of a closed hyperbolic root ball. -/
def windowPositivePiece (Gamma : SurfaceGroup) (n : ℕ) : Prop :=
  compactPositivePiece (WindowGluing Gamma (Metric.closedBall UpperHalfPlane.I (n : ℝ)) n)

/-- Both directions preserve the actual genus and boundary indices through
proved homeomorphisms; the finite gluing is not merely an abstract graph. -/
theorem compactPositivePiece_iff_window (Gamma : SurfaceGroup) :
    compactPositivePiece (OrbitSurface Gamma) ↔ ∃ n : ℕ, windowPositivePiece Gamma n := by
  constructor
  · rintro ⟨K, hK, B, p, b, hp, ⟨E⟩⟩
    obtain ⟨n, F, hF, ⟨EF⟩, _, _, _⟩ := compact_pair_window_model Gamma hK E
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact ⟨n, range F, isCompact_range hF.continuous, hF.toHomeomorph '' B,
      p, b, hp, ⟨EF⟩⟩
  · rintro ⟨n, K, hK, B, p, b, hp, ⟨E⟩⟩
    let g : K → OrbitSurface Gamma :=
      fun x => (closedBallWindowHomeomorph Gamma n x.val).val
    have hg : IsEmbedding g :=
      IsEmbedding.subtypeVal.comp
        ((closedBallWindowHomeomorph Gamma n).isEmbedding.comp IsEmbedding.subtypeVal)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact ⟨range g, isCompact_range hg.continuous, hg.toHomeomorph '' B,
      p, b, hp, ⟨imagePairModel E hg⟩⟩

/-- A faithful countable geometric exhaustion. Measurability of the finite
occurrence events is a separate unproved obligation, not a new input field. -/
theorem compactPositivePiece_eq_iUnion :
    {Gamma : SurfaceGroup | compactPositivePiece (OrbitSurface Gamma)} =
      ⋃ n : ℕ, {Gamma | windowPositivePiece Gamma n} := by
  ext Gamma
  simpa only [mem_ofPred_eq, mem_iUnion] using compactPositivePiece_iff_window Gamma

end WP.V5.Local.ConformalWitness.Handles
