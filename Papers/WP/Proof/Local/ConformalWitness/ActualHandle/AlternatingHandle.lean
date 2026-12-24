import Papers.WP.Proof.Local.ConformalWitness.ActualHandle.ActualPair
import Papers.WP.Proof.Local.ConformalWitness.SpineComplement.ActualCollared
import Papers.WP.Proof.Local.ConformalWitness.Handles.WindowOccurrence

/-! ONE original Borel geometric screen now genuinely produces a compact
positive-genus standard pair and a true finite FULL-window gluing witness.
No claim of Borel measurability of arbitrary existential embeddings is made. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ActualHandle

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.SpineComplement WP.V5.Local.ConformalWitness.Handles
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1 WP.Topology

/-- The normal geometric/Borel witness, original labels, metric support and
short curves produce SAME-D genus-one homeomorphisms in every open U. -/
theorem exists_alternating_genus_one_neighborhood (Gamma : SurfaceGroup) (n : ℕ)
    (h : alternatingPair Gamma n) :
    letI := nativeMetric Gamma
    ∃ a : Fin 2 → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧ alternatingRays a ∧
      (∀ i, parameterFibers Gamma selfAllowed (a i) (a i)) ∧
      parameterFibers Gamma crossAllowed (a 0) (a 1) ∧
      ∃ N : EmbeddedNetwork.{0,0} (OrbitSurface Gamma), ∃ labels : Fin 2 ≃ N.Edge,
        N.vertices = {root Gamma} ∧ Nat.card N.Edge = 2 ∧
        (∀ i, N.start (labels i) = 0 ∧
          N.finish (labels i) = dist UpperHalfPlane.I (a i • UpperHalfPlane.I) ∧
          N.finish (labels i) ≤ (n : ℝ) ∧
          N.curve (labels i) '' Icc 0 (N.finish (labels i)) =
            range (projectedSegment Gamma (a i))) ∧
        N.support = ⋃ i : Fin 2, range (projectedSegment Gamma (a i)) ∧
        N.support ⊆ Metric.closedBall (root Gamma) (n : ℝ) ∧
        ∀ U : Set (OrbitSurface Gamma), IsOpen U → N.support ⊆ U →
          ∃ D : NeighborhoodData N, D.region ⊆ U ∧ StrongTrace.SpineCollars D ∧
            IsPathConnected {p : D.region | p.val ∉ N.support} ∧
            Nat.card (D.rotation.BoundaryCycle N) = 1 ∧
            Nonempty (StandardOrientable.PairModel D.region
              {p | p.val ∈ frontier D.region} 1 1) := by
  let := nativeMetric Gamma
  obtain ⟨a, ha, hAlt, hf, hcross, N, labels, hv, he, hl, hN, hBall, hD⟩ :=
    exists_alternating_one_boundary_neighborhood Gamma n h
  refine ⟨a, ha, hAlt, hf, hcross, N, labels, hv, he, hl, hN, hBall, ?_⟩
  intro U hU hNU
  obtain ⟨D, hDU, hC, hConn, hcard⟩ := hD U hU hNU
  exact ⟨D, hDU, hC, hConn, hcard, actual_rose_pairModel Gamma a N hN D hv he hcard hC⟩

/-- Actual compact positive genus on the original quotient, not numerical
metadata or a finite-graph surrogate. -/
theorem alternatingPair_compactPositivePiece (Gamma : SurfaceGroup) (n : ℕ)
    (h : alternatingPair Gamma n) : compactPositivePiece (OrbitSurface Gamma) := by
  let := nativeMetric Gamma
  obtain ⟨_, _, _, _, _, N, _, _, _, _, _, _, hD⟩ :=
    exists_alternating_genus_one_neighborhood Gamma n h
  obtain ⟨D, _, _, _, _, hPair⟩ := hD univ isOpen_univ (subset_univ _)
  exact ⟨D.region, D.compact, {p | p.val ∈ frontier D.region}, 1, 1, zero_lt_one, hPair⟩

/-- The same actual screen forces a genuine finite FULL-window handle model;
this does not assert arbitrary window occurrence is Borel. -/
theorem alternatingPair_exists_window_positive (Gamma : SurfaceGroup) (n : ℕ)
    (h : alternatingPair Gamma n) : ∃ m : ℕ, windowPositivePiece Gamma m :=
  (compactPositivePiece_iff_window Gamma).mp (alternatingPair_compactPositivePiece Gamma n h)

end WP.V5.Local.ConformalWitness.ActualHandle
