import Papers.WP.Proof.Local.DenseCarrierOverlap.Count
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Source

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
open WP.V5.NSSecond
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)
 (Top:MulticurveTopology.{u,v,w,z} G H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
include Top Slices

/-- Literal actual trace-intersecting/coincident NS pairs have O(n)
WP probability absolute mean, before ALL bounded tests and amplitudes.
No positive compact-density bound is extended by an assumption. -/
theorem actual_intersecting_pair_wp_dense (T:ℝ)(hT:0≤T)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop):
 ∃C:ℝ,0<C ∧∀ᶠm in atTop,∀(f q:ℝ→ℝ)(b0 b1:ℝ),0≤b0→0≤b1→
  (∀x,|f x|≤b0)→(∀x,|q x|≤b1)→
  (∫⁻X,ENNReal.ofReal |intersectingPairSum (A.model (gs m) (ns m) X) f q T|
    ∂wpProbability G (gs m) (ns m))≤ENNReal.ofReal (C*b0*b1*(ns m:ℝ)):=by
 obtain ⟨D,hD,hModels⟩:=uniform_actual_intersecting_pairs.{u,w} T hT
 obtain ⟨K,hK,hCount⟩:=bounded_physical_carrier_count_dense A Top hcA W0 Slices
  (4*T) (4*T) (by positivity) gs ns hg hd
 refine ⟨D*K,mul_pos hD hK,?_⟩
 filter_upwards [hCount,hg.eventually_ge_atTop 3] with m hm hgm
 intro f q b0 b1 hb0 hb1 hf hq
 have hst:WP.Stable (gs m) (ns m):=by unfold WP.Stable;omega
 have hAll(X:G.Moduli (gs m) (ns m) (fun _=>0)):=hModels (A.model (gs m) (ns m) X)
  (hcA (gs m) (ns m) X) (chosenSourceLift (A.model (gs m) (ns m) X).surface)
 choose SP J hPool hBound using hAll
 let beta(X:G.Moduli (gs m) (ns m) (fun _=>0)):=WP.V5.RawFibre.sourceCuspEquiv W0 (gs m) (ns m) hst X
 have hCard(X:G.Moduli (gs m) (ns m) (fun _=>0)):
  (((pairCatalogue (A.model (gs m) (ns m) X) T).image (J X)).card:ℝ)≤
   (Nat.card (PhysicalBoundedCarrier (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
    (SP X) (4*T) (4*T)):ℝ):=by
  exact_mod_cast active_pool_card_le_physical_count (A.model (gs m) (ns m) X)
   (hcA (gs m) (ns m) X) (chosenSourceLift (A.model (gs m) (ns m) X).surface)
   (beta X) (SP X) T _ (hPool X)
 have hp(X:G.Moduli (gs m) (ns m) (fun _=>0)):
  ENNReal.ofReal |intersectingPairSum (A.model (gs m) (ns m) X) f q T|≤
   ENNReal.ofReal (D*b0*b1)*
    (Nat.card (PhysicalBoundedCarrier (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
     (SP X) (4*T) (4*T)):ℝ≥0∞):=by
  calc
   _≤ENNReal.ofReal (D*b0*b1*
     (Nat.card (PhysicalBoundedCarrier (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
      (SP X) (4*T) (4*T)):ℝ)):=
    ENNReal.ofReal_le_ofReal ((hBound X f q b0 b1 hb0 hb1 hf hq).trans
     (mul_le_mul_of_nonneg_left (hCard X) (by positivity)))
   _=_:=by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
 calc
  _≤∫⁻X,ENNReal.ofReal (D*b0*b1)*
    (Nat.card (PhysicalBoundedCarrier (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
     (SP X) (4*T) (4*T)):ℝ≥0∞) ∂wpProbability G (gs m) (ns m):=lintegral_mono hp
  _=ENNReal.ofReal (D*b0*b1)*
    ∫⁻X,(Nat.card (PhysicalBoundedCarrier (A.model (gs m) (ns m) X) (hcA (gs m) (ns m) X)
     (SP X) (4*T) (4*T)):ℝ≥0∞) ∂wpProbability G (gs m) (ns m):=
   lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  _≤ENNReal.ofReal (D*b0*b1)*ENNReal.ofReal (K*(ns m:ℝ)):=by
   gcongr
   exact hm SP
  _=ENNReal.ofReal ((D*K)*b0*b1*(ns m:ℝ)):=by
   rw [←ENNReal.ofReal_mul (by positivity)]
   congr 1
   ring

end WP.V5.DenseOverlap
