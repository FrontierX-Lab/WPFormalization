import Papers.WP.Proof.Local.DenseNonsimpleL1.Signed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.DenseNonsimpleL1
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Stage1.OrbitalEndpoint WP.V5.DenseNonsimpleMean

/-- Exact reciprocal passage from the paper's normal n->infinity,
g=o(n), diverging-genus branch. No artificial positive-density rate is
assumed and finite exceptional indices remain free. -/
theorem dense_ratio_of_cusp_regime (gs ns:ℕ→ℕ)
 (hg:Tendsto gs atTop atTop)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun m=>(gs m:ℝ)/(ns m:ℝ)) atTop (𝓝 0)):
 Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop:=by
 have hp:∀ᶠm in atTop,0<(gs m:ℝ)/(ns m:ℝ):=by
  filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 1] with m hgm hnm
  exact div_pos (by exact_mod_cast (show 0<gs m by omega))
   (by exact_mod_cast (show 0<ns m by omega))
 have hgt:Tendsto (fun m=>(gs m:ℝ)/(ns m:ℝ)) atTop (𝓝[>] (0:ℝ)):=
  tendsto_nhdsWithin_iff.mpr ⟨hr,hp⟩
 simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hgt

/-- Actual NS part of the original cusp-dominated orbital L1 statement,
for its diverging-genus branch. Same physical all-positive repetitions,
1/n normalization and SAME critical source functional are retained. -/
theorem original_nonsimple_cusp_dominated_l1_diverging_genus
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun m=>(gs m:ℝ)/(ns m:ℝ)) atTop (𝓝 0))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∀ᶠm in atTop,Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ))
   (wpProbability G (gs m) (ns m))) ∧
 Tendsto (fun m=>∫X,|nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)-
   criticalNonsimpleFunctional M f T| ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0):=by
 have hd:=dense_ratio_of_cusp_regime gs ns hg hn hr
 refine ⟨?_,original_nonsimple_dense_signed_l1 A hcA W0 Slices M N Top gs ns hg hd f T B hf⟩
 have hi:=(original_nonsimple_signed_dense_first_mean A hcA W0 Slices M N Top gs ns hg hd f T B hf).1
 filter_upwards [hi] with m hm
 exact hm.div_const _

end WP.V5.DenseNonsimpleL1
