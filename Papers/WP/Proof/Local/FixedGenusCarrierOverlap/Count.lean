import Papers.WP.Proof.Local.FixedGenusCarrierOverlap.Orbits
import Papers.WP.Proof.Local.RootedOrbitLinear.Probability
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.FixedOverlap
open WP.V5.DenseOverlap
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)
 (Top:MulticurveTopology.{u,v,w,z} G H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
include Top Slices

/-- Actual physical area/perimeter bounded carriers have O(n) source
mean for every diverging-genus dense sequence. The original coherent cusp
labels and SAME physical carrier family are supplied internally. -/
theorem bounded_physical_carrier_count_fixed_genus_cusp (Amax W:ℝ)(hW:0≤W)
 (g:ℕ):
 ∃C:ℝ,0<C ∧∀ᶠm in atTop,
  ∀SP:∀X:G.Moduli g m (fun _=>0),
   SupportingPieceClassics (A.model g m X) (hcA g m X),
  (∫⁻X,(Nat.card (PhysicalBoundedCarrier (A.model g m X)
    (hcA g m X) (SP X) Amax W):ℝ≥0∞)
    ∂wpProbability G g m)≤ENNReal.ofReal (C*(m:ℝ)):=by
 obtain ⟨C,hC,hBound⟩:=actual_all_orders_fixed_genus_linear_cusp P G H Top
  (WP.V5.Stage1.JointTopology.eulerCap Amax) W hW g
 refine ⟨C,hC,?_⟩
 filter_upwards [hBound,eventually_ge_atTop (3:ℕ)] with m hm hnm
 intro SP
 have hst:WP.Stable g m:=by unfold WP.Stable;omega
 have hn:1 ≤ m:=by omega
 let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g m hst
 have hLabels:SourceLabelsAgree A hcA beta W0 hst:=
  fun X i=>WP.V5.RawFibre.sourceCuspEquiv_labels W0 g m hst X i
 have hb:=WP.V5.Stage1.RootedOrbitLinear.actual_probability_count_le_normalized_catalogue
  A Top hcA W0 Slices hst hn beta hLabels
  (by intro he;have hh:=congrArg Prod.snd he;omega)
  (by intro he;have hh:=congrArg Prod.snd he;omega) Amax W SP
 exact hb.trans hm

end WP.V5.FixedOverlap
