import Papers.WP.Proof.RandomGeometry.V5BCNative.CutLiteralSupport.Event

/-! The actual product-splice support has the original geometric first cut.
No independent graph/forest support premise or new decoder is inserted. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutLiteralSupport
open Common RootCone SourceTail FixedCutProduct CutReconstruction FirstCut VertexRoot
open WP.V5.Brownian.BC.Geometry MeasureTheory

/-- The entire strict Code trajectory is the literal concatenation. Its
original first lambda-quadratic cut is i, so every later graph/noescape
consumer may use its actual CutPair, not a surrogate angular event. -/
theorem fibre_original_code_first_cut (S : SourceFamily) (i : ℕ)
    (T : ClassicalSpineSource zeroSpineType) :
    ∀ᵐ q ∂fibreLaw S i zeroSpineType,∃ w : Spine 0,
      w.val=join (i+1) q.1 q.2 ∧ firstLiteralSpineCut w=(i : ℕ∞) ∧
      CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0 := by
  filter_upwards [fibre_join_strict_earliest S i zeroSpineType T] with q hq
  let w : Spine 0 := ⟨join (i+1) q.1 q.2,hq.1⟩
  refine ⟨w,rfl,(earliestCutEvent_iff_literal_first w i).mp hq.2,?_⟩
  exact (spineCutPair_iff w i).mpr hq.2.2

end WP.V5.Brownian.BC.CutLiteralSupport
