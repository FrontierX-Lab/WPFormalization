import Papers.WP.Proof.Local.PositiveGenusScreenRecord.Pointwise
import Papers.WP.Proof.Local.PositiveGenusNativeEnvelope.Sums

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
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.FrameRight WP.V5.Local.PositiveEnvelope
open WP.V5.BoundedCodes WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
  {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- True original unnormalized frame-mass estimate. The event is Borel and
the restricted carrier index is genuinely finite, so its whole tuple sum
integrates to the original physical carrier fibres by Tonelli. -/
theorem actual_screen_frame_mass_le_positive_fibres (N : ℕ) :
    frameMeasure (sourceGroup B.surface h)
      {fr | alternatingPair (readFrameSurface (sourceGroup B.surface h) fr) N}≤
      positivePhysicalFibreSum B hc h l beta SP (N:ℝ) (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ)) := by
  let : Finite (PositiveCarriers B hc l beta SP (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ))):=
    Finite.of_injective (positiveCarrierStarKey B hc l beta SP)
      (positiveCarrierStarKey_injective B hc l beta SP)
  have hset : MeasurableSet {fr | alternatingPair (readFrameSurface (sourceGroup B.surface h) fr) N}:=
    (measurableSet_alternatingPair N).preimage (measurable_readFrameSurface (sourceGroup B.surface h))
  calc
    _=∫⁻fr,screenFrameObservable B h N fr ∂frameMeasure (sourceGroup B.surface h):=by
      symm
      exact lintegral_indicator_one hset
    _≤∫⁻fr,positivePhysicalFrameSum B hc h l beta SP N fr ∂frameMeasure (sourceGroup B.surface h):=
      lintegral_mono (actual_screen_indicator_le_positive_physical_sum B hc h l beta SP N)
    _=positivePhysicalFibreSum B hc h l beta SP (N:ℝ) (screenTypeCap N) (screenTypeCap N) (80*(N:ℝ)):=by
      unfold positivePhysicalFrameSum positivePhysicalFibreSum physicalCarrierFibre
      exact lintegral_tsum (fun Y=>(measurable_ambientPhysical_observable B hc h SP Y.val.val
        (N:ℝ) 2 (fun _=>1) measurable_const).aemeasurable)

end WP.V5.Local.ScreenRecord
