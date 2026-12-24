import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.Cauchy
import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Weighted
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Radon

/-! Positive linear functional and RMK representation for the SAME actual
normal source at finite positive density. All orbital inputs are proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
universe u v w z
namespace WP.V5.Spectral.AmbientPositive
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit PositiveDensityRadon
open WP.V5.AmbientPhysical CuspDominated MeasureTheory Set Filter
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
 (b:HuangBump)(ell testBound:ℝ)(hEll:1 ≤ ell)(hTestBound:0 ≤ testBound)
 (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*ell) testBound)
include B W D Top MI AC RH hg hlam hd hEll hTestBound hTest

theorem positive_expectation_value (phi:MultiplierTest):
 Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   exceptionalStatistic S b X phi/(gs i:ℝ) ∂wpProbability G (gs i) (ns i))
   atTop (𝓝 (multiplierValue S b gs ns phi)) ∧
 (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
   exceptionalStatistic S b X phi/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
 Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
   |exceptionalStatistic S b X phi/(gs i:ℝ)-multiplierValue S b gs ns phi|
   ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0):=by
 obtain ⟨_hc,m,_hv,hi,hm⟩:=positive_smooth_spectral_Cauchy
   Top A AC B W M D MI S RH gs ns hg lam hlam hd b phi (multiplier_test_exceptional phi)
   ell testBound hEll hTestBound hTest
 have hp:=eventual_actual_wp_probability G gs ns hg lam hlam hd
 have he:=expectation_tendsto_of_L1 (fun i=>wpProbability G (gs i) (ns i)) _ hp hi m hm
 have hv:multiplierValue S b gs ns phi=m:=he.limUnder_eq
 rw [hv]
 exact ⟨he,hi,hm⟩

theorem positive_linear_functional:
 ∃L:MultiplierTest→ₗ[ℝ]ℝ,(∀phi,L phi=multiplierValue S b gs ns phi) ∧
   (∀phi:MultiplierTest,(∀x:ℝ,0 ≤ phi x)→0 ≤ L phi):=by
 have hlim:=positive_expectation_value A B W M D Top MI AC S RH gs ns hg lam hlam hd
   b ell testBound hEll hTestBound hTest
 have hadd:∀phi chi:MultiplierTest,multiplierValue S b gs ns (phi+chi)=
   multiplierValue S b gs ns phi+multiplierValue S b gs ns chi:=by
   intro phi chi
   apply tendsto_nhds_unique (hlim (phi+chi)).1
   apply ((hlim phi).1.add (hlim chi).1).congr'
   filter_upwards [(hlim phi).2.1,(hlim chi).2.1] with i hpi hci
   rw [←integral_add hpi hci]
   apply integral_congr_ae
   exact Eventually.of_forall (fun X=>by
     simpa only [FunLike.coe_add,Pi.add_apply,add_div] using
       (congrArg (fun t:ℝ=>t/(gs i:ℝ)) (WP.V5.AmbientPhysical.actual_exceptional_statistic_add A S RH b X phi chi)).symm)
 have hmul:∀(r:ℝ)(phi:MultiplierTest),multiplierValue S b gs ns (r • phi)=
   r*multiplierValue S b gs ns phi:=by
   intro r phi
   apply tendsto_nhds_unique (hlim (r • phi)).1
   apply ((hlim phi).1.const_mul r).congr
   intro i
   rw [←integral_const_mul]
   apply integral_congr_ae
   exact Eventually.of_forall (fun X=>by
     simpa only [FunLike.coe_smul,mul_div_assoc] using
       (congrArg (fun t:ℝ=>t/(gs i:ℝ)) (actual_exceptional_statistic_smul S b X r phi)).symm)
 let L : MultiplierTest →ₗ[ℝ] ℝ :=
   { toFun := multiplierValue S b gs ns
     map_add' := hadd
     map_smul' := hmul }
 refine ⟨L,fun _=>rfl,?_⟩
 intro phi hphi
 exact ge_of_tendsto (hlim phi).1 (Eventually.of_forall (fun i=>integral_nonneg (fun X=>
   div_nonneg (tsum_nonneg (fun j=>ActualPrefix.exceptionalTerm_nonneg S b X phi hphi j))
     (Nat.cast_nonneg _))))

theorem positive_multiplier_radon:
 ∃!mu:Measure AboveOne,mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
   ∀phi:MultiplierTest,((∫x:AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi) ∧
   (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     exceptionalStatistic S b X phi/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
   Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
     |exceptionalStatistic S b X phi/(gs i:ℝ)-(∫x:AboveOne,phi x ∂mu)|
     ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0):=by
 obtain ⟨L,hL,hpos⟩:=positive_linear_functional
   A B W M D Top MI AC S RH gs ns hg lam hlam hd b ell testBound hEll hTestBound hTest
 obtain ⟨mu,hmu,hmLocal,hmTest⟩:=positive_smooth_functional_has_radon L hpos
 refine ⟨mu,⟨hmu,hmLocal,?_⟩,?_⟩
 · intro phi
   have he:(∫x:AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi:=
     (hmTest phi).trans (hL phi)
   have hh:=positive_expectation_value A B W M D Top MI AC S RH gs ns hg lam hlam hd
     b ell testBound hEll hTestBound hTest phi
   exact ⟨he,hh.2.1,by rw [he];exact hh.2.2⟩
 · intro nu hnu
   let : IsLocallyFiniteMeasure mu:=hmLocal
   let : IsLocallyFiniteMeasure nu:=hnu.2.1
   apply locally_finite_measure_eq_of_multiplier_tests nu mu
   intro phi
   exact (hnu.2.2 phi).1.trans ((hmTest phi).trans (hL phi)).symm


/-- Two actual sequences at the SAME positive density have the same
multiplier functional because their actual Omega polynomial approximants
are identical. This does not assume any desired spectral law. -/
lemma positive_value_sequence_independent (gs' ns':ℕ→ℕ) (hg':Tendsto gs' atTop atTop)
    (hd':Tendsto (fun i=>(ns' i:ℝ)/(gs' i:ℝ)) atTop (𝓝 lam)) (phi:MultiplierTest) :
    multiplierValue S b gs ns phi=multiplierValue S b gs' ns' phi := by
  obtain ⟨_hc,m,hv,hi,hm⟩:=positive_smooth_spectral_Cauchy Top A AC B W M D MI S RH
    gs ns hg lam hlam hd b phi (multiplier_test_exceptional phi) ell testBound hEll hTestBound hTest
  obtain ⟨_hc',m',hv',hi',hm'⟩:=positive_smooth_spectral_Cauchy Top A AC B W M D MI S RH
    gs' ns' hg' lam hlam hd' b phi (multiplier_test_exceptional phi) ell testBound hEll hTestBound hTest
  have he:multiplierValue S b gs ns phi=m:=
    (expectation_tendsto_of_L1 (fun i=>wpProbability G (gs i) (ns i)) _
      (eventual_actual_wp_probability G gs ns hg lam hlam hd) hi m hm).limUnder_eq
  have he':multiplierValue S b gs' ns' phi=m':=
    (expectation_tendsto_of_L1 (fun i=>wpProbability G (gs' i) (ns' i)) _
      (eventual_actual_wp_probability G gs' ns' hg' lam hlam hd') hi' m' hm').limUnder_eq
  exact he.trans ((tendsto_nhds_unique hv hv').trans he'.symm)

end WP.V5.Spectral.AmbientPositive
