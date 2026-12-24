import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Ordering
import Papers.WP.Proof.Local.PairCutCover.Bounds

/-! True cut-edge budget makes the ALL original order sum finite. Root
caps/edge coverage are actual geometry, not a supplied truncation result. -/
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
local instance finitePairDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance finitePairFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) {W:ℝ}
  (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ)

/-- A genuine eligible ordered pair sees at most 2(M+2) physical cut
edges. Thus large cut orders contain no actual contributing pair at all. -/
theorem windowPairOrbitalSum_eq_zero_of_order_large (r:ℕ) (s:Window B r W)
    (hr:2*(Mcap+2)<r):windowPairOrbitalSum B hc l beta s Mcap f q T S=0:=by
  unfold windowPairOrbitalSum nativePairOrbitalSum
  apply ENNReal.tsum_eq_zero.mpr
  intro roots
  exact (Nat.not_le_of_gt hr (PairCutCover.eligible_edge_bound
    (descriptor B hc l beta s) roots.val roots.property)).elim

/-- Exact finite original Window expression, including r=0 and the upper
endpoint 2(M+2), with the genuine inverse edge factorial. -/
theorem actual_inverse_factorial_orbital_pair_orderings_finite:
    (∑r∈Finset.range (2*(Mcap+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑'s:Window B r W,windowPairOrbitalSum B hc l beta s Mcap f q T S)=
      ∑'F:ShortCatalogue B W,cataloguePairOrbitalSum B hc l beta F Mcap f q T S:=by
  rw [←actual_inverse_factorial_orbital_pair_orderings B hc l beta Mcap f q T S]
  symm
  apply tsum_eq_sum
  intro r hr
  have hh:2*(Mcap+2)<r:=by
    have hle:2*(Mcap+2)+1≤r:=by simpa only [Finset.mem_range,not_lt] using hr
    omega
  simp_rw [windowPairOrbitalSum_eq_zero_of_order_large B hc l beta Mcap f q T S r _ hh]
  simp

end WP.V5.AHPairWindows
