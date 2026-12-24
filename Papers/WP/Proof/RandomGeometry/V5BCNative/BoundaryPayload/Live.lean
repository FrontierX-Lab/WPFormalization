import Papers.WP.Proof.RandomGeometry.V5BCNative.BoundaryPayload.Boundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.CutLiteralSupport.Event

/-! SAME original marked finite tree and genuine live prefix, with its
strict positive N-M residual and entire finite boundary payloads. -/
noncomputable section
namespace WP.V5.Brownian.BC.BoundaryPayload
open Common FirstCut HeadBlob VertexRoot CutLiteralSupport
open WP.V5.Brownian.BC.Geometry

/-- All actual finite root-boundary payloads agree on a matched live
prefix. Native N is q.shape.numLeaves; total leaf count is N+1. -/
theorem actual_live_root_boundary_payload (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : i+2≤h)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (u b : Vertex (.inr w)) (j k : Fin 3)
    (hu : blobProjection (.inr w) u=blobProjection (.inr w) (rootVertex _))
    (he : Paired (.inr w) u j b k)
    (p : List Bool) (hb : b.val=some p) (t : AngleTree) (L : ℝ)
    (ht : trace (.inr w) p=some (.finite t,L)) :
    ∃ T : AngleTree,decode q.1 q.2.1=graftPrefix h (takePrefix h w.val) T ∧
      T.numLeaves=q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧ 0<T.numLeaves ∧
      prefixMass h (takePrefix h w.val)<q.1.numLeaves ∧
      trace (.inl ⟨q.1,q.2.1⟩) p=some (.finite t,L) := by
  obtain ⟨T,hT,hs,hpos,hM⟩ := actual_live_prefix_reconstruction h q (takePrefix h w.val) hp
  exact ⟨T,hT,hs,hpos,hM,
    whole_root_finite_boundary_payload w ⟨q.1,q.2.1⟩ h T hT i hi hc u b j k hu he p hb t L ht⟩

/-- The detector is the actual first CutPair and reads tau+2. It is not a
one-step Markov time and a cemetery observation is never decoded as a tree. -/
theorem actual_first_cut_live_root_boundary_payload (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (hp : Common.Followup.actualPrefixCode h q=Sum.inr (takePrefix h w.val))
    (i : ℕ) (hi : firstLiteralSpineCut w=(i : ℕ∞)) (hh : i+2≤h)
    (u b : Vertex (.inr w)) (j k : Fin 3)
    (hu : blobProjection (.inr w) u=blobProjection (.inr w) (rootVertex _))
    (he : Paired (.inr w) u j b k)
    (p : List Bool) (hb : b.val=some p) (t : AngleTree) (L : ℝ)
    (ht : trace (.inr w) p=some (.finite t,L)) :
    ∃ T : AngleTree,decode q.1 q.2.1=graftPrefix h (takePrefix h w.val) T ∧
      T.numLeaves=q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧ 0<T.numLeaves ∧
      prefixMass h (takePrefix h w.val)<q.1.numLeaves ∧
      trace (.inl ⟨q.1,q.2.1⟩) p=some (.finite t,L) := by
  have hevent := (earliestCutEvent_iff_literal_first w i).mpr hi
  have hc := (spineCutPair_iff w i).mpr hevent.2
  exact actual_live_root_boundary_payload h q w hp i hh hc u b j k hu he p hb t L ht

end WP.V5.Brownian.BC.BoundaryPayload
