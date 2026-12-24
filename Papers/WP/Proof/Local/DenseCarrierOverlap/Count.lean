import Papers.WP.Proof.Local.DenseCarrierOverlap.Orbits
import Papers.WP.Proof.Local.RootedOrbitLinear.Probability
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.DenseOverlap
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
theorem bounded_physical_carrier_count_dense (Amax W:ℝ)(hW:0≤W)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop):
 ∃C:ℝ,0<C ∧∀ᶠm in atTop,
  ∀SP:∀X:G.Moduli (gs m) (ns m) (fun _=>0),
   SupportingPieceClassics (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X),
  (∫⁻X,(Nat.card (PhysicalBoundedCarrier (A.model (gs m) (ns m) X)
    (hcA (gs m) (ns m) X) (SP X) Amax W):ℝ≥0∞)
    ∂wpProbability G (gs m) (ns m))≤ENNReal.ofReal (C*(ns m:ℝ)):=by
 obtain ⟨C,hC,hBound⟩:=actual_all_orders_dense_linear P G H Top
  (WP.V5.Stage1.JointTopology.eulerCap Amax) W hW gs ns hg hd
 refine ⟨C,hC,?_⟩
 filter_upwards [hBound,hg.eventually_ge_atTop 3,hd.eventually (eventually_gt_atTop (0:ℝ))] with m hm hgm hnm
 intro SP
 have hst:WP.Stable (gs m) (ns m):=by unfold WP.Stable;omega
 have hn:1≤ns m:=by
  by_contra hh
  have hz:ns m=0:=by omega
  simp only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hnm
 let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 (gs m) (ns m) hst
 have hLabels:SourceLabelsAgree A hcA beta W0 hst:=
  fun X i=>WP.V5.RawFibre.sourceCuspEquiv_labels W0 (gs m) (ns m) hst X i
 have hb:=WP.V5.Stage1.RootedOrbitLinear.actual_probability_count_le_normalized_catalogue
  A Top hcA W0 Slices hst hn beta hLabels
  (by intro he;have hh:=congrArg Prod.fst he;omega)
  (by intro he;have hh:=congrArg Prod.fst he;omega) Amax W SP
 exact hb.trans hm

omit Top Slices in
/-- The actual number of cusps diverges in the normal dense branch. -/
theorem dense_cusps_tendsto (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop):Tendsto ns atTop atTop:=by
 apply tendsto_atTop.mpr
 intro b
 filter_upwards [hg.eventually_ge_atTop b,hg.eventually_ge_atTop 1,
  hd.eventually_ge_atTop 1] with m hgb hgp hnm
 have hgr:0<(gs m:ℝ):=by exact_mod_cast (show 0<gs m by omega)
 have hle:(gs m:ℝ)≤(ns m:ℝ):=by
  simpa only [one_mul] using (le_div_iff₀ hgr).mp hnm
 have hgn:gs m≤ns m:=by exact_mod_cast hle
 exact hgb.trans hgn

end WP.V5.DenseOverlap
