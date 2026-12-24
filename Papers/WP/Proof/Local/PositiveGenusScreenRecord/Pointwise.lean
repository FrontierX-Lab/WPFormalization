import Papers.WP.Proof.Local.PositiveGenusScreenRecord.AtFrame
import Papers.WP.Proof.Local.FrameRight.SurfaceLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.ScreenRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.PositiveStarCount WP.V5.Local.SupportEvent WP.V5.Local.FixedTuple
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.TupleIntegral WP.V5.Local.FrameRight
open WP.V5.BoundedCodes WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
  {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- Literal original alternating screen on the true source frame quotient. -/
def screenFrameObservable (N : ℕ) : FrameBundle (sourceGroup B.surface h)→ℝ≥0∞ :=
  {fr | alternatingPair (readFrameSurface (sourceGroup B.surface h) fr) N}.indicator (fun _=>1)

/-- Original physical tuple observables summed over the SAME bounded positive
carrier family, retaining multiplicity. The tuple test is the literal constant 1. -/
def positivePhysicalFrameSum (N : ℕ) (fr : FrameBundle (sourceGroup B.surface h)) : ℝ≥0∞ :=
  ∑'Y : PositiveCarriers B hc l beta SP (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ)),
    quotientTupleSum (sourceGroup B.surface h) (N:ℝ) 2
      (ambientPhysicalTupleSubset B hc h SP Y.val.val 2)
      (ambientPhysicalTupleSubset_invariant B hc h SP Y.val.val 2) (fun _=>1) fr

/-- The original event indicator is pointwise dominated on the actual frame
quotient. There is no Gamma-dependent tuple-only test and no probability
or rare-event estimate in the hypotheses. -/
theorem actual_screen_indicator_le_positive_physical_sum (N : ℕ)
    (fr : FrameBundle (sourceGroup B.surface h)) :
    screenFrameObservable B h N fr≤positivePhysicalFrameSum B hc h l beta SP N fr := by
  induction fr using Quotient.inductionOn with
  | h x =>
    by_cases hScreen : alternatingPair (reframedSurface (sourceGroup B.surface h) x) N
    · obtain ⟨Y,a,hw,hp⟩:=actual_screen_has_bounded_positive_carrier_record B hc h l beta SP x N hScreen
      have htuple : (1:ℝ≥0∞)≤quotientTupleSum (sourceGroup B.surface h) (N:ℝ) 2
          (ambientPhysicalTupleSubset B hc h SP Y.val.val 2)
          (ambientPhysicalTupleSubset_invariant B hc h SP Y.val.val 2) (fun _=>1)
          (frameProjection (sourceGroup B.surface h) x) := by
        rw [quotientTupleSum_projection]
        unfold tupleSum
        have hmem : a∈ambientPhysicalTupleSubset B hc h SP Y.val.val 2:=hp
        have ht:=ENNReal.le_tsum (f:=fun b : PrimitiveDeckTuple (sourceGroup B.surface h) 2=>
          if b∈ambientPhysicalTupleSubset B hc h SP Y.val.val 2 then
            (windowFrames (sourceGroup B.surface h) (N:ℝ) 2 b).indicator
              (fun _=>(1:ℝ≥0∞)) x else 0) a
        simpa only [ite_eq_left hmem,Set.indicator_of_mem hw] using ht
      have hsum:=htuple.trans (ENNReal.le_tsum (f:=fun Z :
          PositiveCarriers B hc l beta SP (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ))=>
          quotientTupleSum (sourceGroup B.surface h) (N:ℝ) 2
            (ambientPhysicalTupleSubset B hc h SP Z.val.val 2)
            (ambientPhysicalTupleSubset_invariant B hc h SP Z.val.val 2) (fun _=>1)
            (frameProjection (sourceGroup B.surface h) x)) Y)
      change (if alternatingPair (reframedSurface (sourceGroup B.surface h) x) N then 1 else 0)≤_
      rw [ite_eq_left hScreen]
      exact hsum
    · change (if alternatingPair (reframedSurface (sourceGroup B.surface h) x) N then 1 else 0)≤_
      rw [ite_eq_right hScreen]
      exact bot_le

end WP.V5.Local.ScreenRecord
