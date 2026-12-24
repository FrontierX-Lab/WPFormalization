import Papers.WP.Proof.Local.ConformalWitness.PositivePieceDetection.Detection

noncomputable section
open Set Topology MeasureTheory Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.CompactPairPlanarity

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowGroup WP.V5.Local.Factorial
open WP.V5.Local.ConformalWitness.PositivePieceDetection
open WP.V5.Local.ConformalWitness.BasedLoops

/-- Definition-free usual compact-pair criterion: every actual compact
standard pair has its ORIGINAL geometric genus index zero. -/
theorem not_positivePiece_iff_all_pairs_zero {X : Type} [TopologicalSpace X] :
    ¬ Handles.compactPositivePiece X ↔
      ∀ (K : Set X), IsCompact K → ∀ (B : Set K) (p b : ℕ),
        Nonempty (WP.Topology.StandardOrientable.PairModel K B p b) → p = 0 := by
  constructor
  · intro h K hK B p b hE
    by_contra hp
    exact h ⟨K, hK, B, p, b, Nat.pos_of_ne_zero hp, hE⟩
  · intro h hp
    obtain ⟨K, hK, B, p, b, hpos, hE⟩ := hp
    exact (Nat.ne_of_gt hpos) (h K hK B p b hE)

/-- Under the ORIGINAL full-window TV and actual prelimit rare-screen
estimate, almost EVERY actual quotient has NO compact positive-genus pair.
No selected genus constant, probability-defined planarity or named conformal
conclusion replaces the literal universal original compact-surface statement. -/
theorem ae_all_compact_pairs_genus_zero_of_window_tv
    (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hInv : ∀ h : PSL2, mu.map (fun Gamma => reframedSurface Gamma h) = mu)
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((nu k).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0))
    (hzero : ∀ n : ℕ, Tendsto (fun k =>
      ((nu k) {Gamma | alternatingPair Gamma n}).toReal) atTop (𝓝 0)) :
    ∀ᵐ Gamma ∂mu, ∀ (K : Set (OrbitSurface Gamma)), IsCompact K →
      ∀ (B : Set K) (p b : ℕ),
        Nonempty (WP.Topology.StandardOrientable.PairModel K B p b) → p = 0 := by
  have hz := compactPositivePiece_null_of_window_tv mu nu hInv hTV hzero
  have hn : ∀ᵐ Gamma ∂mu, ¬ Handles.compactPositivePiece (OrbitSurface Gamma) := by
    rw [ae_iff]
    simpa only [not_not] using hz
  filter_upwards [hn] with Gamma hGamma
  exact not_positivePiece_iff_all_pairs_zero.mp hGamma

end WP.V5.Local.ConformalWitness.CompactPairPlanarity
