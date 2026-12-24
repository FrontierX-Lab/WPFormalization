import Papers.WP.Proof.Local.PositiveTupleSplit.Whole
import Papers.WP.Proof.Local.TupleIntegral.WindowTests

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition WP.V5.Local.CarrierIntegrability
open WP.V5.Local.TupleIntegral
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The exact source testing scope: an arbitrary bounded Borel function
ONLY on K_R^j. The canonical zero extension keeps every actual tuple value;
no globally bounded extension is supplied as a hypothesis. -/
theorem signed_window_frame_three_support_partition (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : WindowTuple R j → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j univ
      (univTupleSubset_invariant _ j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h)) =
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h))+
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h))+
    (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h)) := by
  apply signed_frame_three_support_partition B hc h SP l R hR j hj (extendWindowTest f)
    (measurable_extendWindowTest f hf) (max C 0)
  intro a
  have hb := extendWindowTest_bound f (max C 0) (le_max_right C 0)
    (fun t => (show ‖f t‖≤C from (Real.norm_eq_abs _).symm ▸ hC t).trans (le_max_left C 0)) a
  simpa only [Real.norm_eq_abs] using hb

end WP.V5.Stage1.PositiveTupleSplit
