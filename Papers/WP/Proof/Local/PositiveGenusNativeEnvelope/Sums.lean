import Papers.WP.Proof.Local.PositiveGenusNativeEnvelope.Bounded
import Papers.WP.Proof.Local.PositiveGenusStarCount.Mean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.Local.PositiveEnvelope
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.PositiveStarCount WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.LabelledPositiveCount
open WP.V5.Local.ParabolicMean WP.V5.RawFibre
open WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

/-- A multiplicity-preserving sum over the original positive carrier family.
No measurability or statistical result is stored in this definition. -/
def positivePhysicalFibreSum (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)
    (R : ℝ) (K M : ℕ) (W : ℝ) : ℝ≥0∞ :=
  ∑'Y : PositiveCarriers B hc l beta SP K M W,
    physicalCarrierFibre B hc h SP R 2 (fun _=>1) Y.val

theorem uniform_positive_physical_sum_bound (R : ℝ) (hR : 0≤R)
    (K M : ℕ) (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ≥0∞,C≠∞ ∧∀(B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
      (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
      (n : ℕ) (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc),
      positivePhysicalFibreSum B hc h l beta SP R K M W≤
        C*(∑'_Y : PositiveCarriers B hc l beta SP K M W,(1:ℝ≥0∞)) := by
  obtain ⟨C,hC,hbound⟩:=uniform_bounded_positive_physical_carrier_fibre.{u,v} R hR K M W hW
  refine ⟨C,hC,?_⟩
  intro B hc h l n beta SP
  calc
    _≤∑'Y : PositiveCarriers B hc l beta SP K M W,C*(1:ℝ≥0∞):=
      ENNReal.tsum_le_tsum (fun Y=>by simpa only [mul_one] using hbound B hc h l n beta SP Y)
    _=C*(∑'_Y : PositiveCarriers B hc l beta SP K M W,(1:ℝ≥0∞)):=
      ENNReal.tsum_mul_left

end WP.V5.Local.PositiveEnvelope
