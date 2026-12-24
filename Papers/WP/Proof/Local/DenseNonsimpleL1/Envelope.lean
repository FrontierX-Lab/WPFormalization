import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.RealMoment
import Papers.WP.Proof.Local.DenseNonsimpleFirstMean.Signed
import Papers.WP.Proof.Local.DenseAHSecondMean.Finite
import Papers.WP.Proof.Local.DenseCarrierOverlap.Overlap

/-! A genuine actual second-moment upper envelope, obtained from the
source S2 comparison plus the literal original O(g) overlap. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.DenseNonsimpleL1
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.NonsimpleFirstMean WP.V5.AHS2CurrentJoin WP.V5.OrbitalS2
open WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.OrbitalEndpoint
open WP.V5.DenseNonsimpleMean WP.V5.DenseAHSecond WP.V5.DenseOverlap WP.V5.NonsimpleL2
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
  (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
  (Top:MulticurveTopology.{u,v,w,z} G H)
include hcA W0 Slices N Top

/-- Genuine actual dense n^-2 second-moment envelope, from the complete
AH c2 kernel and actual O(n) physical overlap. No random moment/variance
bound is a source premise. -/
theorem original_dense_second_moment_envelope
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hfn:∀x,0≤f x):
 ∃(U:ℕ→ℝ)(L:ℝ),Tendsto U atTop (𝓝 L) ∧L≤(criticalNonsimpleFunctional M f T)^2 ∧
  ∀ᶠm in atTop,IsProbabilityMeasure (wpProbability G (gs m) (ns m)) ∧
   Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ))
    (wpProbability G (gs m) (ns m)) ∧
   Integrable (fun X=>(nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ))^2)
    (wpProbability G (gs m) (ns m)) ∧
   (∫X,(nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ))^2
    ∂wpProbability G (gs m) (ns m))≤U m:=by
 let K:=WP.V5.Stage1.JointTopology.eulerCap (4*T)+3
 let Q:Finset (ℕ×ℕ):=(Finset.range K).product (Finset.range K)
 let Vg(g n:ℕ):ℝ:=∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
  genusMeanContribution M q0 q1 z0.val z1.val f T g n
 let Vn(g n:ℕ):ℝ:=∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
  genusNMeanContribution M q0 q1 z0.val z1.val f T g n
 obtain ⟨L,hVL,hL⟩:=actual_finite_dense_second_mean_with_upper M W0 Slices N Q K (by dsimp [K];omega)
  gs ns hg hd f T B hf hfn
 obtain ⟨C,hC,hOverlap⟩:=actual_intersecting_pair_wp_dense A Top hcA W0 Slices T hf.1 gs ns hg hd
 let U(m:ℕ):ℝ:=Vn (gs m) (ns m)+C*B^2/(ns m:ℝ)
 have hns:=dense_cusps_tendsto gs ns hg hd
 have hNR:Tendsto (fun m=>(ns m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hns
 have hInv:Tendsto (fun m=>(ns m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hNR
 have hErr:Tendsto (fun m=>C*B^2/(ns m:ℝ)) atTop (𝓝 0):=by
  simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=C*B^2)).mul hInv
 refine ⟨U,L,by simpa only [add_zero] using hVL.add hErr,hL,?_⟩
 have hGR:Tendsto (fun m=>(gs m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hg
 have hLarge:∀ᶠm in atTop,2*T/Real.pi+2<(gs m:ℝ):=hGR.eventually (eventually_gt_atTop _)
 filter_upwards [hg.eventually_ge_atTop 3,hns.eventually_ge_atTop 1,hLarge,hOverlap,
  hg.eventually_ge_atTop (2*(WP.V5.Stage1.JointTopology.eulerCap (4*T)+2)+1)]
  with m hgm hnm hLargeM hOm hCap
 have hst:Stable (gs m) (ns m):=by unfold Stable;omega
 have hgp:0<(gs m:ℝ):=by exact_mod_cast (show 0<gs m by omega)
 have hnp:0<(ns m:ℝ):=by exact_mod_cast (show 0<ns m by omega)
 have hmass:G.wpMeasure (gs m) (ns m) (fun _=>0) univ≠0:=by
  have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G (gs m) (ns m) hst hnm
  have hm:G.wpMeasure (gs m) (ns m) (fun _=>0) univ=ENNReal.ofReal (cuspVolume G (gs m) (ns m)):=
   (ENNReal.ofReal_toReal (G.finite_volume _ _ _ hst (by simp))).symm
  rw [hm]
  exact (ENNReal.ofReal_pos.mpr hv).ne'
 have hProb:=wpProbability_isProbabilityMeasure G (gs m) (ns m) hst hmass
 have hi:=(original_nonsimple_probability_mean A hcA W0 Slices M N Top hgm hnm T hf.1 hLargeM f B hf hfn).1
 have hiG:=hi.div_const (gs m:ℝ)
 have hiN:=hi.div_const (ns m:ℝ)
 have hv0:0≤Vg (gs m) (ns m):=Finset.sum_nonneg (fun q0 _=>Finset.sum_nonneg (fun q1 _=>
  Finset.sum_nonneg (fun z0 _=>Finset.sum_nonneg (fun z1 _=>
   genus_mean_nonnegative M q0 q1 z0.val z1.val _ _ f T hfn))))
 have hOb:=hOm f f B B hf.2.1 hf.2.1 hf.2.2.2.2.1 hf.2.2.2.2.1
 have hOdiv:(∫⁻X,ENNReal.ofReal |WP.V5.NSSecond.intersectingPairSum
    (A.model (gs m) (ns m) X) f f T| ∂wpProbability G (gs m) (ns m))/
   ENNReal.ofReal ((gs m:ℝ)^2)≤ENNReal.ofReal (C*B^2*(ns m:ℝ)/(gs m:ℝ)^2):=by
  calc
   _≤ENNReal.ofReal (C*B*B*(ns m:ℝ))/ENNReal.ofReal ((gs m:ℝ)^2):=by gcongr
   _=_:=by
    rw [←ENNReal.ofReal_div_of_pos (sq_pos_of_pos hgp)]
    congr 1
    ring
 have hNNG:(∫⁻X,ENNReal.ofReal ((nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ))^2)
   ∂wpProbability G (gs m) (ns m))≤ENNReal.ofReal (Vg (gs m) (ns m)+C*B^2*(ns m:ℝ)/(gs m:ℝ)^2):=by
  rw [normalized_square_lintegral _ hgp]
  have hb:=original_nonsimple_second_moment_upper M W0 Slices N Top hgm hnm T (by omega) f B hf hfn
  have he:=hb.trans (add_le_add le_rfl hOdiv)
  change _≤ENNReal.ofReal (Vg (gs m) (ns m))+ENNReal.ofReal (C*B^2*(ns m:ℝ)/(gs m:ℝ)^2) at he
  exact he.trans_eq (ENNReal.ofReal_add hv0 (by positivity)).symm
 have hRealG:=real_second_of_nn_bound hiG.aestronglyMeasurable (show 0≤Vg (gs m) (ns m)+C*B^2*(ns m:ℝ)/(gs m:ℝ)^2 by positivity) hNNG
 have hScale:(fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
    (nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ))^2)=
   fun X=>((gs m:ℝ)/(ns m:ℝ))^2*(nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(gs m:ℝ))^2:=by
  funext X
  field_simp
 have hVn:Vn (gs m) (ns m)=((gs m:ℝ)/(ns m:ℝ))^2*Vg (gs m) (ns m):=by
  dsimp only [Vn,Vg,genusNMeanContribution]
  simp_rw [Finset.mul_sum]
 refine ⟨hProb,hiN,?_,?_⟩
 · rw [hScale]
   exact hRealG.1.const_mul _
 · rw [hScale,integral_const_mul]
   calc
    _≤((gs m:ℝ)/(ns m:ℝ))^2*(Vg (gs m) (ns m)+C*B^2*(ns m:ℝ)/(gs m:ℝ)^2):=
     mul_le_mul_of_nonneg_left hRealG.2 (sq_nonneg _)
    _=U m:=by
     dsimp only [U]
     rw [hVn]
     field_simp

end WP.V5.DenseNonsimpleL1
