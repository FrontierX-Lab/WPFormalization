import Papers.WP.Proof.Geometry.ActualCuspDominatedSimpleMean.FirstMean
import Papers.WP.Proof.Local.CuspDominatedNonsimple.Source
import Papers.WP.Proof.Spectral.ActualOrbitalSplit.Literal
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability

/-! The original full statistic at arbitrary varying genera, including
sphere and torus indices. Only cusp divergence and g/n -> 0 are used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Topology
namespace WP.V5.AllGenusOrbital
open WP.External.ShortFillingGeometry
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.OrbitalEndpoint WP.V5.OrbitalPartition

theorem original_full_orbital_cusp_first_mean
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (H:HyperbolicCurveGeometry.{u,v,w} G)(Top:MulticurveTopology.{u,v,w,z} G H)
 (MI:MirzakhaniIntegration G H Top)(A:AmbientRealization H)
 (AC:AmbientCurveCompatibility A Top)(SB:SourceBundle A AC.complete_domain)
 (W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   huangPrimitiveOrbital H X f T/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
 Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   huangPrimitiveOrbital H X f T/(ns i:ℝ) ∂wpProbability G (gs i) (ns i))
   atTop (𝓝 (criticalOrbitalFunctional M f T)):=by
 have hS:=WP.V5.FixedSimple.original_simple_cusp_dominated_first_mean
   H Top MI gs ns hn hr f T B hf
 have hNS:=WP.V5.CuspDominatedNS.original_nonsimple_cusp_dominated_l1
   A AC.complete_domain W0 Slices M N Top gs ns hn hr f T B hf
 have hNM:Tendsto (fun i=>∫X,nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(ns i:ℝ)
   ∂wpProbability G (gs i) (ns i)) atTop (𝓝 (criticalNonsimpleFunctional M f T)):=by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [hNS.1,hn.eventually_ge_atTop 3,
    (tendsto_order.mp hNS.2).2 eps heps] with i hi hni hei
  let : IsProbabilityMeasure (wpProbability G (gs i) (ns i)):=
    WP.V5.Spectral.SharpFirstMoment.positive_cusps_probability G (gs i) (ns i)
      (by unfold WP.Stable;omega) (by omega)
  rw [Real.dist_eq]
  have hEq:(∫X,nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(ns i:ℝ)
    -criticalNonsimpleFunctional M f T ∂wpProbability G (gs i) (ns i))=
    (∫X,nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(ns i:ℝ)
      ∂wpProbability G (gs i) (ns i))-criticalNonsimpleFunctional M f T:=by
   rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [←hEq]
  exact abs_integral_le_integral_abs.trans_lt hei
 have hInt:∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   huangPrimitiveOrbital H X f T/(ns i:ℝ)) (wpProbability G (gs i) (ns i)):=by
  filter_upwards [hS.1,hNS.1] with i hs hns
  exact (hs.add hns).congr (Eventually.of_forall (fun X=>by
   dsimp only [Pi.add_apply]
   rw [WP.V5.ActualOrbitalSplit.original_orbital_eq_simple_add_nonsimple A Top AC X f T B hf,
     add_div]))
 refine ⟨hInt,?_⟩
 unfold criticalOrbitalFunctional
 apply (hS.2.add hNM).congr'
 filter_upwards [hS.1,hNS.1] with i hs hns
 rw [←integral_add hs hns]
 apply integral_congr_ae
 exact Eventually.of_forall (fun X=>by
  dsimp only
  rw [WP.V5.ActualOrbitalSplit.original_orbital_eq_simple_add_nonsimple A Top AC X f T B hf,
    add_div])

end WP.V5.AllGenusOrbital
