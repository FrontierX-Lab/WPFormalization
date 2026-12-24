import Papers.WP.Proof.Local.CuspDominatedNonsimple.Subsequence
import Papers.WP.Proof.Local.FixedGenusNonsimpleL1.Signed
import Papers.WP.Proof.Local.DenseNonsimpleL1.Regime

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.CuspDominatedNS
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.Stage1.OrbitalEndpoint WP.V5.DenseNonsimpleMean

/-- Actual signed NS is eventually WP-L1 for arbitrary genera once
cusps diverge. The window prefix is uniform in g and derived internally. -/
theorem original_nonsimple_cusp_integrable
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 ∀ᶠi in atTop,Integrable (fun X=>nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(ns i:ℝ))
  (wpProbability G (gs i) (ns i)):=by
 filter_upwards [hn.eventually_ge_atTop (⌊2*T/Real.pi⌋₊+3)] with i hi
 have hp:=(WP.V5.CuspAllocation.original_nonsimple_probability_n_mean_large_cusp
  A hcA W0 Slices M N Top (gs i) (ns i) _ T B (WP.V5.HuangLinearity.huangTest_pos_part hf)
  (fun x=>le_max_right _ _) hi).1
 have hm:=(WP.V5.CuspAllocation.original_nonsimple_probability_n_mean_large_cusp
  A hcA W0 Slices M N Top (gs i) (ns i) _ T B (WP.V5.HuangLinearity.huangTest_neg_part hf)
  (fun x=>le_max_right _ _) hi).1
 have hiF:Integrable (fun X=>nonsimpleOrbital (A.model (gs i) (ns i) X) f T)
   (wpProbability G (gs i) (ns i)):=
  (hp.sub hm).congr (Eventually.of_forall (fun X=>
   (WP.V5.NonsimpleLinearity.nonsimple_pos_sub_neg (A.model (gs i) (ns i) X) f T).symm))
 exact hiF.div_const _

/-- The COMPLETE actual nonsimple cusp-dominated L1 limit, with arbitrary
varying genera including 0/1/2. Every subsequence restricts the SAME actual
source A/W0/Slices/M/N. No compatibility or limiting-value field is used. -/
theorem original_nonsimple_cusp_dominated_l1
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∀ᶠi in atTop,Integrable (fun X=>nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(ns i:ℝ))
   (wpProbability G (gs i) (ns i))) ∧
 Tendsto (fun i=>∫X,|nonsimpleOrbital (A.model (gs i) (ns i) X) f T/(ns i:ℝ)-
   criticalNonsimpleFunctional M f T| ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0):=by
 refine ⟨original_nonsimple_cusp_integrable A hcA W0 Slices M N Top gs ns hn f T B hf,?_⟩
 apply tendsto_of_subseq_tendsto
 intro psi hpsi
 rcases constant_subsequence_or_tendsto (fun i=>gs (psi i)) with ⟨c,phi,hphi,hconst⟩|hg
 · refine ⟨phi,?_⟩
   have h:= (WP.V5.FixedNonsimpleL1.original_nonsimple_fixed_genus_signed_l1
    A hcA W0 Slices M N Top c f T B hf).comp (hn.comp (hpsi.comp hphi))
   apply h.congr'
   filter_upwards [] with i
   dsimp only [Function.comp_def]
   rw [hconst i]
 · refine ⟨id,?_⟩
   simpa only [id_eq] using
    (WP.V5.DenseNonsimpleL1.original_nonsimple_cusp_dominated_l1_diverging_genus
     A hcA W0 Slices M N Top (fun i=>gs (psi i)) (fun i=>ns (psi i)) hg (hn.comp hpsi)
     (hr.comp hpsi) f T B hf).2

end WP.V5.CuspDominatedNS
