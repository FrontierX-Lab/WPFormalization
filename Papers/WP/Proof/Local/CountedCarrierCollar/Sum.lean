import Papers.WP.Proof.Local.BoundedRecordCollar.Uniform

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.CountedCollar
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport
open WP.V5.Local.FiberLocalization WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc) (A W : ℝ)

/-- The literal root region in the actual complete source group of the
preassigned bounded carrier record, with no new metric or normalization. -/
def recordRootRegion (Y : PhysicalBoundedCarrier B hc SP A W) (rho : ℝ) :
    Set (FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val) :=
  let q:=carrierRecord B hc l beta SP Y.val
  let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
  let Gamma:=(starGroup B hc l beta h q).val
  frameBase Gamma ⁻¹' coreNeighborhood Gamma S.domain (source_core_invariant S Gamma rfl) rho

/-- Literal sum of clipped two-root integrals over ALL original bounded
physical carriers and their preassigned actual complete-source records. -/
def twoRootIntegralSum (rho : ℝ)
    (F : ∀Y : PhysicalBoundedCarrier B hc SP A W,
      FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val ×
      FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val→ℝ≥0∞) : ℝ≥0∞ :=
  ∑'Y : PhysicalBoundedCarrier B hc SP A W,
    ∫⁻x,∫⁻y,((recordRootRegion B hc l beta h SP A W Y rho)×ˢ
      (recordRootRegion B hc l beta h SP A W Y rho)).indicator (F Y) (x,y)
        ∂frameMeasure (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val
        ∂frameMeasure (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val

/-- ALL original bounded physical carriers are counted, with their own
actual complete-source frame measures. This is a spatial integration bound,
not an assertion assigning overlapping pairs to carriers. -/
theorem sum_actual_record_two_root_integrals_le_count (hW : 0≤W) (rho : ℝ) (hrho : 0≤rho)
    (F : ∀Y : PhysicalBoundedCarrier B hc SP A W,
      FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val ×
      FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val→ℝ≥0∞)
    (C : ℝ≥0∞) (hF : ∀Y x y,F Y (x,y)≤C) :
    (∑'Y : PhysicalBoundedCarrier B hc SP A W,
      ∫⁻x,∫⁻y,((recordRootRegion B hc l beta h SP A W Y rho)×ˢ
        (recordRootRegion B hc l beta h SP A W Y rho)).indicator (F Y) (x,y)
          ∂frameMeasure (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val
          ∂frameMeasure (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val)≤
      (Nat.card (PhysicalBoundedCarrier B hc SP A W) : ℝ≥0∞) *
        (C*(ENNReal.ofReal A+ENNReal.ofReal
          (((WP.V5.Stage1.JointTopology.eulerCap A+2 : ℕ) : ℝ)*W*Real.sinh rho))^2) :=by
  have each (Y : PhysicalBoundedCarrier B hc SP A W) :=
    WP.V5.Stage1.BoundedRecord.actual_bounded_record_two_root_collar_integral_le B hc l beta h SP A W hW Y
  have hEach (Y : PhysicalBoundedCarrier B hc SP A W) :
      (∫⁻x,∫⁻y,((recordRootRegion B hc l beta h SP A W Y rho)×ˢ
        (recordRootRegion B hc l beta h SP A W Y rho)).indicator (F Y) (x,y)
          ∂frameMeasure (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val
          ∂frameMeasure (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val)≤
        C*(ENNReal.ofReal A+ENNReal.ofReal
          (((WP.V5.Stage1.JointTopology.eulerCap A+2 : ℕ) : ℝ)*W*Real.sinh rho))^2 :=by
    obtain ⟨hDeck,hBound⟩:=each Y
    exact hBound rho hrho (F Y) C (hF Y)
  let : Finite (PhysicalBoundedCarrier B hc SP A W):=physicalBoundedCarrier_finite B hc l beta SP A W
  let := Fintype.ofFinite (PhysicalBoundedCarrier B hc SP A W)
  calc
    _ ≤ ∑'_Y : PhysicalBoundedCarrier B hc SP A W,C*(ENNReal.ofReal A+ENNReal.ofReal
          (((WP.V5.Stage1.JointTopology.eulerCap A+2 : ℕ) : ℝ)*W*Real.sinh rho))^2 :=
      ENNReal.tsum_le_tsum hEach
    _ = _ :=by rw [tsum_fintype];simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

end WP.V5.Stage1.CountedCollar
