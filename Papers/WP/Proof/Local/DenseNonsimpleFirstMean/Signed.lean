import Papers.WP.Proof.Local.DenseNonsimpleFirstMean.Source
import Papers.WP.Proof.Local.ActualNonsimpleTestLinearity.Source
import Papers.WP.Proof.Spectral.Huang.ActualIntegralLinearity.Functional

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
namespace WP.V5.DenseNonsimpleMean
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalRankless
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.OrbitalTypeBudget
open WP.V5.SourceLabels WP.V5.Stage1.RootedGenus WP.V5.RootRegularity WP.V5.OuterAssembly
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFiniteMean WP.V5.OrbitalPartition
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalAllocation WP.V5.SourceUnbox

open WP.V5.NonsimpleFirstMean WP.V5.Stage1.OrbitalEndpoint
open WP.V5.NonsimpleLinearity WP.V5.HuangLinearity
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)

include W0 Slices N in
/-- The actual critical NS functional respects signed parts. This is
proved from the existing genuine integral identity and the deterministic
critical scalar limit; it is not an extra condition on the source. -/
theorem critical_nonsimple_pos_sub_neg (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 criticalNonsimpleFunctional M f T=
  criticalNonsimpleFunctional M (fun t=>max (f t) 0) T-
  criticalNonsimpleFunctional M (fun t=>max (-f t) 0) T:=by
 have hr:=WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 Slices M N
 have h:=nonsimple_div_tendsto M hr f T B hf
 have hp:=nonsimple_div_tendsto M hr _ T B (huangTest_pos_part hf)
 have hn:=nonsimple_div_tendsto M hr _ T B (huangTest_neg_part hf)
 apply tendsto_nhds_unique h
 apply (hp.sub hn).congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
 rw [WP.V5.AHIntegralLinearity.omega_pos_sub_neg M W0 Slices N lam hlam f T B hf,sub_div]

include hcA W0 Slices N Top in
/-- The SAME literal all-repetition ambient statistic has the critical
first mean for every signed Huang test. Its actual WP-L1 and eventual
parent gates are produced in the proof, not assumed as mean fields. -/
theorem original_nonsimple_signed_dense_first_mean
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∀ᶠm in atTop,Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T)
   (wpProbability G (gs m) (ns m))) ∧
 Tendsto (fun m=>∫X,nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)
   ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (criticalNonsimpleFunctional M f T)):=by
 have hp:=original_nonsimple_dense_first_mean A hcA W0 Slices M N Top gs ns hg hd
  (fun x=>max (f x) 0) T B (huangTest_pos_part hf) (fun x=>le_max_right _ _)
 have hn:=original_nonsimple_dense_first_mean A hcA W0 Slices M N Top gs ns hg hd
  (fun x=>max (-f x) 0) T B (huangTest_neg_part hf) (fun x=>le_max_right _ _)
 have hi:∀ᶠm in atTop,Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T)
   (wpProbability G (gs m) (ns m)):=by
  filter_upwards [hp.1,hn.1] with m hpi hni
  exact (hpi.sub hni).congr (Eventually.of_forall (fun X=>
   (nonsimple_pos_sub_neg (A.model (gs m) (ns m) X) f T).symm))
 refine ⟨hi,?_⟩
 rw [critical_nonsimple_pos_sub_neg A hcA W0 Slices M N f T B hf]
 apply (hp.2.sub hn.2).congr'
 filter_upwards [hp.1,hn.1] with m hpi hni
 rw [←integral_sub (hpi.div_const _) (hni.div_const _)]
 apply integral_congr_ae
 exact Eventually.of_forall (fun X=>by
  dsimp only
  rw [nonsimple_pos_sub_neg (A.model (gs m) (ns m) X) f T,sub_div])

end WP.V5.DenseNonsimpleMean
