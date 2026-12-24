import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.Physical
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Source
import Papers.WP.Proof.Spectral.Huang.CuspSpectralParameterEndpoint.Vague

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.AmbientCuspEndpoint
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open CriticalCountProof CriticalMeanProof PhysicalEnergy PhysicalFamily CuspDominated
open AmbientPositive CuspEndpoint MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported

/-- Pure conversion between the two faithful cusp-dominated domains;
no statistical or spectral statement is used. -/
lemma cusp_quotient_domain (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop atTop):
 Tendsto ns atTop atTop ∧ Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0):=by
 have hev:∀ᶠi in atTop,1≤gs i ∧ gs i≤ns i:=by
   filter_upwards [hg.eventually_ge_atTop 1,hd.eventually_ge_atTop 1] with i hgi hdi
   refine ⟨hgi,?_⟩
   have hgp:0<(gs i:ℝ):=by exact_mod_cast (show 0<gs i by omega)
   have hgr:(gs i:ℝ)≤ns i:=by simpa only [one_mul] using (le_div_iff₀ hgp).mp hdi
   exact_mod_cast hgr
 refine ⟨tendsto_atTop_mono' atTop (hev.mono (fun _ h=>h.2)) hg,?_⟩
 apply (hd.const_div_atTop 1).congr'
 filter_upwards [hev] with i hi
 have hgp:(gs i:ℝ)≠0:=by exact_mod_cast (show gs i≠0 by omega)
 have hnp:(ns i:ℝ)≠0:=by exact_mod_cast (show ns i≠0 by omega)
 field_simp [hgp,hnp]

/-- The same actual full-multiplicity finite-positive family and the same
ALL-genus cusp-limit are joined before taking lambda to infinity. The
diagonal/vague theorem is reused from its pure sole owner. No HCG,
orbital/mean/limit field or endpoint premise remains. -/
theorem actual_positive_to_cusp_vague_endpoint
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (A:AmbientRealization H){hc:CompleteAmbient A}(B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)(hGraph:SourceGraphCertificates W)(b:HuangBump):
 ∃nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
 ∃nuInf:WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
   (Continuous nu ∧ AmbientActualFamilyProperty A B W hGraph nu ∧ AmbientCharacterization M nu) ∧
   (∀(gs ns:ℕ→ℕ),Tendsto ns atTop atTop→
     Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0)→
     nuInf.toMeasure.Regular ∧ IsLocallyFiniteMeasure nuInf.toMeasure ∧
     ∀F:C_c(ActualOperator.LowEnergy,ℝ),
       (∀ᶠi in atTop,∀hs:WP.Stable (gs i) (ns i),
         Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
           (∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W (gs i) (ns i) hs X).group
             (hGraph (gs i) (ns i) hs X))/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
       ∀eps:ℝ,0<eps→∀ᶠi in atTop,∀hs:WP.Stable (gs i) (ns i),
         (∫X:G.Moduli (gs i) (ns i) (fun _=>0),
           |(∫e,F e ∂ActualOperator.lowEnergyMeasure (sourceLift W (gs i) (ns i) hs X).group
             (hGraph (gs i) (ns i) hs X))/(ns i:ℝ)-(∫e,F e ∂nuInf.toMeasure)|
           ∂wpProbability G (gs i) (ns i))<eps) ∧
   Tendsto (fun lam:PositiveDensity=>
     WP.Probability.LocallyFiniteRadonMeasure.scale ActualOperator.LowEnergy
       (NNReal.mk ((lam.val)⁻¹) (inv_nonneg.mpr lam.property.le)) (nu lam)) atTop (𝓝 nuInf):=by
 obtain ⟨nu,hnu,_hu⟩:=actual_positive_density_with_characterization A B W S RH hGraph M D Top MI AC b
 have hSource:=normal_actual_to_source A B W S RH hGraph nu hnu.1.2.1
 obtain ⟨muInf,hInf,_hInfUnique⟩:=WP.V5.AmbientMultiplicity.all_genus_joint_source_operator_measure
   A B W M D Top MI AC S RH hGraph b
 let g0:ℕ→ℕ:=fun _=>0
 let n0:ℕ→ℕ:=fun i=>i+3
 have hn0:Tendsto n0 atTop atTop:=tendsto_add_atTop_nat 3
 have hr0:Tendsto (fun i=>(g0 i:ℝ)/(n0 i:ℝ)) atTop (𝓝 0):=by
   simpa only [g0,Nat.cast_zero,zero_div] using
     (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0))
 have hRef:=hInf.1.1 g0 n0 hn0 hr0
 let nuInf:WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy:=
   ⟨muInf,hRef.2.1,hRef.1⟩
 have hCusp:∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
   Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop atTop→CuspPhysicalLimitAt S gs ns nuInf.toMeasure:=by
   intro gs ns hg hd
   have hh:=cusp_quotient_domain gs ns hg hd
   exact hInf.1.1 gs ns hh.1 hh.2
 refine ⟨nu,nuInf,⟨hnu.1.1,hnu.1.2.1,hnu.2⟩,hInf.2,?_⟩
 exact cusp_vague_endpoint S nu hSource nuInf hCusp
end WP.V5.Spectral.AmbientCuspEndpoint
