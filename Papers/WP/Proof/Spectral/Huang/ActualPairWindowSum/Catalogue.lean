import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Source
import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Factorial
import Papers.WP.Proof.Local.GlobalPairWindows.AllWindows

/-! Actual physical common-cut target = literal catalogue AH pair sum.
Both definitions retain the actual cut and every ordered eligible root;
there is no abstract tuple fibre or artificial kernel model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.AHCommonMinimum WP.V5.AHPairCut WP.V5.WindowRecords WP.V5.BoundedCodes
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance cataloguePairDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance cataloguePairFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

/-- Literal original common-cut weighted target is exactly the complete
actual short-catalogue sum. No factorial or Jacobian has yet been inserted. -/
theorem actual_pair_target_sum_eq_catalogue (f q:ℝ→ℝ) (T:ℝ):
    (∑'t:PairCatalogueTarget B hc l beta T,
      ENNReal.ofReal (targetOrbitalValue B hc l beta t 0 f T)*
        ENNReal.ofReal (targetOrbitalValue B hc l beta t 1 q T))=
    ∑'F:ShortCatalogue B (2*T),
      cataloguePairOrbitalSum B hc l beta F (JointTopology.eulerCap (4*T)) f q T T:=by
  exact ENNReal.tsum_sigma' _

end WP.V5.AHPairWindows
