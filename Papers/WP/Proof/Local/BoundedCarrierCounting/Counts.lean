import Papers.WP.Proof.Local.BoundedCarrierCounting.Budgets
import Papers.WP.Proof.Local.GenuineCutSupport.RootCovariance

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.BoundedCarrierCount
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.CarrierCount
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- A subset of ORIGINAL physical carriers, selected by an actual SAME-image
area/perimeter witness. It is NOT defined as the range of a code map. -/
def PhysicalBoundedCarrier (A W : ℝ) := {Y : CarrierImage B hc SP //
  ∃ (Q : IntrinsicPiece B) (_QD : IntrinsicRegionData B Q) (_QB : IntrinsicBoundaryData B Q),
    Q.point '' intrinsicInterior Q.model=Y.val ∧
      Q.model.surface.area univ≤ENNReal.ofReal A ∧ boundaryLength Q.boundary≤W}

/-- Actual T-free records, restricted by short physical cuts and the source
ALL-root predicate. This stores no counting, geometry or WP result. -/
def BoundedStarRecord (M : ℕ) (W : ℝ) := {q : StarRecord B hc l beta //
  q.catalogue⊆B.curves.short W ∧
    q.root ∈ eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta) M}

def boundedCarrierRecord (A W : ℝ) (Y : PhysicalBoundedCarrier B hc SP A W) :
    BoundedStarRecord B hc l beta (WP.V5.Stage1.JointTopology.eulerCap A) W := by
  refine ⟨carrierRecord B hc l beta SP Y.val,?_⟩
  obtain ⟨Q,QD,QB,hY,hA,hW⟩ := Y.property
  exact carrierRecord_bounded_of_physical_budget B hc l beta SP Y.val Q QD QB hY A W hA hW

theorem boundedCarrierRecord_injective (A W : ℝ) :
    Function.Injective (boundedCarrierRecord B hc l beta SP A W) := by
  intro Y Z he
  apply Subtype.ext
  apply carrierRecord_injective B hc l beta SP
  exact congrArg Subtype.val he

def boundedStarForget (M : ℕ) (W : ℝ) (q : BoundedStarRecord B hc l beta M W) :
    BoundedRootedCode B hc l W :=
  ⟨⟨q.val.catalogue,q.property.1,q.val.simple,q.val.disjoint⟩,
    (sourceComponentIndex B hc l (nativeEdges B hc l q.val.catalogue)
      (nativeEdges_injective B hc l q.val.catalogue) (nativeEdges_simple B hc l q.val.catalogue q.val.simple)
      (nativeEdges_disjoint B hc l q.val.catalogue q.val.disjoint) beta).symm q.val.root⟩

theorem rawCode_boundedStarForget (M : ℕ) (W : ℝ) (q : BoundedStarRecord B hc l beta M W) :
    rawCode B hc l W (boundedStarForget B hc l beta M W q)=starRawCode B hc l beta q.val := rfl

theorem boundedStarForget_injective (M : ℕ) (W : ℝ) :
    Function.Injective (boundedStarForget B hc l beta M W) := by
  intro q s he
  apply Subtype.ext
  apply starRawCode_injective B hc l beta
  exact congrArg (rawCode B hc l W) he

theorem boundedStarRecord_finite (M : ℕ) (W : ℝ) : Finite (BoundedStarRecord B hc l beta M W) := by
  let : Finite (BoundedRootedCode B hc l W) := boundedRootedCodeFinite B hc l beta W
  exact Finite.of_injective (boundedStarForget B hc l beta M W)
    (boundedStarForget_injective B hc l beta M W)

include l beta in
theorem physicalBoundedCarrier_finite (A W : ℝ) : Finite (PhysicalBoundedCarrier B hc SP A W) := by
  let : Finite (BoundedStarRecord B hc l beta (WP.V5.Stage1.JointTopology.eulerCap A) W) :=
    boundedStarRecord_finite B hc l beta _ W
  exact Finite.of_injective (boundedCarrierRecord B hc l beta SP A W)
    (boundedCarrierRecord_injective B hc l beta SP A W)

/-- A genuine finite cardinal upper bound from the ORIGINAL carrier family
into short actual records with ALL legal roots. No reverse/surjectivity,
window enumeration, factorial factor, or WP expected-count bound is assumed. -/
theorem physical_carrier_count_le_bounded_star_records (A W : ℝ) :
    Nat.card (PhysicalBoundedCarrier B hc SP A W) ≤
      Nat.card (BoundedStarRecord B hc l beta (WP.V5.Stage1.JointTopology.eulerCap A) W) := by
  let : Finite (BoundedStarRecord B hc l beta (WP.V5.Stage1.JointTopology.eulerCap A) W) :=
    boundedStarRecord_finite B hc l beta _ W
  exact Nat.card_le_card_of_injective (boundedCarrierRecord B hc l beta SP A W)
    (boundedCarrierRecord_injective B hc l beta SP A W)

/-- The finite edge cutoff follows from the actual star incidence and the
proved root cap; it is not a separate recording-budget premise. -/
theorem bounded_star_record_edge_count (M : ℕ) (W : ℝ)
    (q : BoundedStarRecord B hc l beta M W) : q.val.catalogue.card≤M+2 := by
  have hr := WP.V5.CutSupport.edge_count_le_boundaryCount
    (D := recordDescriptor B hc l q.val.catalogue q.val.simple q.val.disjoint beta) q.val.root q.val.allIncident
  have hc := (mem_eligibleRoots _ _ _).mp q.property.2
  omega

end WP.V5.Stage1.BoundedCarrierCount
