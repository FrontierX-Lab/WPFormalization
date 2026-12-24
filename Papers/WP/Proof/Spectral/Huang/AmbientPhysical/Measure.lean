import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Cauchy
import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Weighted
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Radon

/-! ACTIVE conditional OWN component: the pending SIMPLE random-L1 premise
is explicit. No new ordinary input or chosen measure definition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
universe u v w z
namespace WP.V5.AmbientPhysical
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit PositiveDensityRadon
open CuspDominated MeasureTheory Set Filter
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
 (gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
 (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
 (b:HuangBump)(ell testBound:ℝ)(hEll:1 ≤ ell)(hTestBound:0 ≤ testBound)
 (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*ell) testBound)
include B W D Top MI AC RH hn hr hEll hTestBound hTest

theorem all_genus_expectation_value (phi:MultiplierTest):
 Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   exceptionalStatistic S b X phi/(ns i:ℝ) ∂wpProbability G (gs i) (ns i))
   atTop (𝓝 (cuspMultiplierValue S b gs ns phi)) ∧
 (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   exceptionalStatistic S b X phi/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
 Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   |exceptionalStatistic S b X phi/(ns i:ℝ)-cuspMultiplierValue S b gs ns phi|
   ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0):=by
 obtain ⟨_hc,m,_hv,hi,hm⟩:=actual_smooth_spectral_Cauchy
   A B W M D Top MI AC S RH gs ns hn hr b phi (multiplier_test_exceptional phi)
   ell testBound hEll hTestBound hTest
 have hp:∀ᶠi in atTop,IsProbabilityMeasure (wpProbability G (gs i) (ns i)):=by
   filter_upwards [hn.eventually_ge_atTop 3] with i hni
   exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) (by omega)
 have he:=expectation_tendsto_of_L1 (fun i=>wpProbability G (gs i) (ns i)) _ hp hi m hm
 have hv:cuspMultiplierValue S b gs ns phi=m:=he.limUnder_eq
 rw [hv]
 exact ⟨he,hi,hm⟩

theorem all_genus_positive_linear_functional:
 ∃L:MultiplierTest→ₗ[ℝ]ℝ,(∀phi,L phi=cuspMultiplierValue S b gs ns phi) ∧
   (∀phi:MultiplierTest,(∀x:ℝ,0 ≤ phi x)→0 ≤ L phi):=by
 have hlim:=all_genus_expectation_value A B W M D Top MI AC S RH gs ns hn hr
   b ell testBound hEll hTestBound hTest
 have hadd:∀phi chi:MultiplierTest,cuspMultiplierValue S b gs ns (phi+chi)=
   cuspMultiplierValue S b gs ns phi+cuspMultiplierValue S b gs ns chi:=by
   intro phi chi
   apply tendsto_nhds_unique (hlim (phi+chi)).1
   apply ((hlim phi).1.add (hlim chi).1).congr'
   filter_upwards [(hlim phi).2.1,(hlim chi).2.1] with i hpi hci
   rw [←integral_add hpi hci]
   apply integral_congr_ae
   exact Eventually.of_forall (fun X=>by
     simpa only [FunLike.coe_add,Pi.add_apply,add_div] using
       (congrArg (fun t:ℝ=>t/(ns i:ℝ)) (WP.V5.AmbientPhysical.actual_exceptional_statistic_add A S RH b X phi chi)).symm)
 have hmul:∀(r:ℝ)(phi:MultiplierTest),cuspMultiplierValue S b gs ns (r • phi)=
   r*cuspMultiplierValue S b gs ns phi:=by
   intro r phi
   apply tendsto_nhds_unique (hlim (r • phi)).1
   apply ((hlim phi).1.const_mul r).congr
   intro i
   rw [←integral_const_mul]
   apply integral_congr_ae
   exact Eventually.of_forall (fun X=>by
     simpa only [FunLike.coe_smul,mul_div_assoc] using
       (congrArg (fun t:ℝ=>t/(ns i:ℝ)) (actual_exceptional_statistic_smul S b X r phi)).symm)
 let L : MultiplierTest →ₗ[ℝ] ℝ :=
   { toFun := cuspMultiplierValue S b gs ns
     map_add' := hadd
     map_smul' := hmul }
 refine ⟨L,fun _=>rfl,?_⟩
 intro phi hphi
 exact ge_of_tendsto (hlim phi).1 (Eventually.of_forall (fun i=>integral_nonneg (fun X=>
   div_nonneg (tsum_nonneg (fun j=>ActualPrefix.exceptionalTerm_nonneg S b X phi hphi j))
     (Nat.cast_nonneg _))))

theorem all_genus_multiplier_radon:
 ∃!mu:Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
   ∀phi:MultiplierTest,((∫x:AboveOne,phi x ∂mu)=cuspMultiplierValue S b gs ns phi) ∧
   (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     exceptionalStatistic S b X phi/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
   Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
     |exceptionalStatistic S b X phi/(ns i:ℝ)-(∫x:AboveOne,phi x ∂mu)|
     ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0):=by
 obtain ⟨L,hL,hpos⟩:=all_genus_positive_linear_functional
   A B W M D Top MI AC S RH gs ns hn hr b ell testBound hEll hTestBound hTest
 obtain ⟨mu,hmu,hmLocal,hmTest⟩:=positive_smooth_functional_has_radon L hpos
 refine ⟨mu,⟨hmu,hmLocal,?_⟩,?_⟩
 · intro phi
   have he:(∫x:AboveOne,phi x ∂mu)=cuspMultiplierValue S b gs ns phi:=
     (hmTest phi).trans (hL phi)
   have hh:=all_genus_expectation_value A B W M D Top MI AC S RH gs ns hn hr
     b ell testBound hEll hTestBound hTest phi
   exact ⟨he,hh.2.1,by rw [he];exact hh.2.2⟩
 · intro nu hnu
   let : IsLocallyFiniteMeasure mu:=hmLocal
   let : IsLocallyFiniteMeasure nu:=hnu.2.1
   apply locally_finite_measure_eq_of_multiplier_tests nu mu
   intro phi
   exact (hnu.2.2 phi).1.trans ((hmTest phi).trans (hL phi)).symm

end WP.V5.AmbientPhysical
