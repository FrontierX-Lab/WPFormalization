import Papers.WP.Proof.Local.MarkedSiblingTail
import Papers.WP.Proof.Local.MarkedSpatialSupport

/-! Uniform diffusive error under the genuine fixed-leaf law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

def siblingError (K : ℝ) (N : ℕ) :=
  actualOrdinaryRightSiblingErrorBelow (rankCeiling K N) ((N:ℝ) ^ ((9:ℝ)/32))

theorem sibling_error_vanishes (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun N => (ChildLaw.conditionedChild N).real (siblingError K N)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hC⟩ := originalHalfType_fixedSize_event_bound
  have hlim : Tendsto (fun N => ((K+1) / c) / (scaleRoot N)^65) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 65 ≠ 0) |>.comp scaleRoot_limit)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,hC,scaleRoot_limit.eventually
    (sibling_below K hK),scaleRoot_limit.eventually_gt_atTop 0] with N hn hN htail hb
  have hd := rankCeiling_le hK N
  rw [← scaleRoot_height] at hd
  have ht := htail (rankCeiling K N) hd
  rw [scaleRoot_error] at ht
  rw [ChildLaw.conditionedChild_eq_fixedSize _ hn]
  apply (hN _ _ ENNReal.ofReal_ne_top ht).trans
  rw [ENNReal.toReal_ofReal (by positivity),← scaleRoot_size N]
  exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
