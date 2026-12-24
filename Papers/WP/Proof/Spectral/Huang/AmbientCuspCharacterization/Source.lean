import Papers.WP.Proof.Spectral.Huang.AmbientCuspCharacterization.Definition
import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Physical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.AmbientCuspCharacterization
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit PositiveDensityRadon
open AmbientPositive AmbientCuspEndpoint PhysicalEnergy PhysicalFamily CuspDominated
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (A:AmbientRealization H){hc:CompleteAmbient A}(B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
include B W D Top MI AC RH

/-- The normal infinity trace/RMK producer identifies any actual source
cusp limit with the SAME multiplier representation. This is an internal
consumer; the final theorem supplies its actual limit property. -/
theorem same_normal_cusp_measure_characterization
 (nu:WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
 (hnu:∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
   Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop atTop→CuspPhysicalLimitAt S gs ns nu.toMeasure):
 CuspCharacterization M nu:=by
 intro b L testBound hL hTestBound hTest psi
 let gs:=referenceGenus
 let ns:ℕ→ℕ:=fun i=>(referenceGenus i)^2
 have hg:Tendsto gs atTop atTop:=referenceGenus_tendsto
 have hd:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop atTop:=by
   have he:(fun i=>(ns i:ℝ)/(gs i:ℝ))=fun i=>(gs i:ℝ):=by
     funext i
     have hp:(gs i:ℝ)≠0:=by dsimp [gs,referenceGenus];positivity
     dsimp only [ns,gs]
     push_cast
     rw [pow_two,mul_div_cancel_right₀ _ hp]
   rw [he]
   exact tendsto_natCast_atTop_atTop.comp hg
 have hdom:=cusp_quotient_domain gs ns hg hd
 have hp:∀ᶠi in atTop,IsProbabilityMeasure (wpProbability G (gs i) (ns i)):=by
   filter_upwards [hdom.1.eventually_ge_atTop 3] with i hi
   exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) (by omega)
 obtain ⟨mu,hmu,_hu⟩:=WP.V5.AmbientPhysical.all_genus_multiplier_radon A B W M D Top MI AC S RH
   gs ns hdom.1 hdom.2 b L testBound hL hTestBound hTest
 let : IsLocallyFiniteMeasure mu:=hmu.2.1
 have hs:mu {x:AboveOne|huangMultiplierA b<x.val}=0:=
   multiplier_supported_upper_of_tests b mu (fun phi hphi=>
     (hmu.2.2 phi).1.trans (cusp_upper_cutoff_value_zero S b gs ns phi hphi))
 have hSmooth:∀phi:SmoothRayTest,
   (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     exceptionalStatistic S b X phi/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
   Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
     |exceptionalStatistic S b X phi/(ns i:ℝ)-(∫x:AboveOne,phi x ∂mu)|
     ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0):=by
   intro phi
   have hh:=WP.V5.AmbientPhysical.all_genus_expectation_value A B W M D Top MI AC S RH
     gs ns hdom.1 hdom.2 b L testBound hL hTestBound hTest phi
   simpa only [(hmu.2.2 phi).1] using hh.2
 have hphys:=WP.V5.AmbientPhysical.cusp_physical_limit_from_multiplier A S RH b gs ns mu hmu.2.1 hs hp hSmooth
 have heq:nu.toMeasure=physicalMeasure b mu:=cusp_physical_limit_unique S gs ns hp _ _
   (hnu gs ns hg hd) hphys
 have hint:(∫E:ActualOperator.LowEnergy,psi (energyToAboveOne b E) ∂nu.toMeasure)=
     cuspMultiplierValue S b gs ns psi:=by
   rw [heq]
   exact (physicalMeasure_integral b mu hs (fun x:AboveOne=>psi x.val)).trans (hmu.2.2 psi).1
 obtain ⟨_hc,m,hm,hi,hlim⟩:=WP.V5.AmbientPhysical.actual_smooth_spectral_Cauchy A B W M D Top MI AC S RH
   gs ns hdom.1 hdom.2 b psi (multiplier_test_exceptional psi) L testBound hL hTestBound hTest
 have hvalue:=WP.V5.AmbientPhysical.all_genus_expectation_value A B W M D Top MI AC S RH
   gs ns hdom.1 hdom.2 b L testBound hL hTestBound hTest psi
 have hmval:m=cuspMultiplierValue S b gs ns psi:=L1_constant_unique
   (fun i=>wpProbability G (gs i) (ns i)) _ hp hi m (cuspMultiplierValue S b gs ns psi) hlim hvalue.2.2
 rw [hint,←hmval]
 exact hm

end WP.V5.Spectral.AmbientCuspCharacterization

namespace WP.V5.Spectral.AmbientCuspCharacterization
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open CriticalCountProof CriticalMeanProof PhysicalEnergy PhysicalFamily CuspDominated
open AmbientPositive AmbientCuspEndpoint MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
theorem actual_joint_endpoint_with_cusp_characterization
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
       (NNReal.mk ((lam.val)⁻¹) (inv_nonneg.mpr lam.property.le)) (nu lam)) atTop (𝓝 nuInf) ∧ CuspCharacterization M nuInf:=by
 obtain ⟨nu,nuInf,hFinite,hActualInf,hEnd⟩:=actual_positive_to_cusp_vague_endpoint A B W M D Top MI AC S RH hGraph b
 have hSourceInf:∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
   Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop atTop→CuspPhysicalLimitAt S gs ns nuInf.toMeasure:=by
   intro gs ns hg hd
   have hh:=cusp_quotient_domain gs ns hg hd
   have hi:=hActualInf gs ns hh.1 hh.2
   refine ⟨hi.1,hi.2.1,?_⟩
   intro F
   obtain ⟨hI,hL⟩:=hi.2.2 F
   have hstable:∀ᶠi in atTop,WP.Stable (gs i) (ns i):=by
     filter_upwards [hg.eventually_ge_atTop 2] with i hgi
     unfold WP.Stable
     omega
   constructor
   · filter_upwards [hstable,hI] with i hs hIi
     simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hIi hs
   · apply tendsto_order.2
     constructor
     · intro c hc
       exact Eventually.of_forall (fun i=>hc.trans_le (integral_nonneg (fun _=>abs_nonneg _)))
     · intro eps heps
       filter_upwards [hstable,hL eps heps] with i hs hLi
       simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hLi hs
 refine ⟨nu,nuInf,hFinite,hActualInf,hEnd,?_⟩
 exact same_normal_cusp_measure_characterization A B W M D Top MI AC S RH nuInf hSourceInf
end WP.V5.Spectral.AmbientCuspCharacterization
