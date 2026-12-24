import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Measure
import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Continuous
import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.PhysicalActual
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Physical

/-! ACTIVE conditional OWN assembly. Higher's ALLgenus SIMPLE random-L1
supplier is still explicit. The physical measure is fixed by the SAME
original anchor, rather than chosen independently for each sequence. -/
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
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving
open CuspDominated PhysicalEnergy MeasureTheory Set Filter

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}

lemma cusp_physical_limit_from_multiplier (A : AmbientRealization H) (S : SpectralGeometry H)
    (RH : AmbientSpectralRealization A S)
    (b : HuangBump) (gs ns : ℕ → ℕ) (mu : Measure AboveOne)
    (hmLocal : IsLocallyFiniteMeasure mu)
    (hsupport : mu {x : AboveOne | huangMultiplierA b < x.val} = 0)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (hSmooth : ∀ phi : SmoothRayTest,
      (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0)=>
        exceptionalStatistic S b X phi/(ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i=>∫X : G.Moduli (gs i) (ns i) (fun _=>0),
        |exceptionalStatistic S b X phi/(ns i : ℝ)-(∫x : AboveOne,phi x ∂mu)|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)) : CuspPhysicalLimitAt S gs ns
            (physicalMeasure b mu) := by
  let : IsLocallyFiniteMeasure mu:=hmLocal
  refine ⟨physicalMeasure_regular b mu,physicalMeasure_locally_finite b mu,?_⟩
  intro F
  obtain ⟨f,hf⟩:=physical_continuous_test_extension b F
  have hi : (∫e,F e ∂physicalMeasure b mu)=(∫x : AboveOne,f x ∂mu):=by
    have h:=physicalMeasure_integral b mu hsupport (f : AboveOne→ℝ)
    have he : (fun e : ActualOperator.LowEnergy=>f (energyToAboveOne b
        e))=(F : ActualOperator.LowEnergy→ℝ):=funext hf
    rw [he] at h
    exact h
  have hs (g n : ℕ) (X : G.Moduli g n (fun _=>0)):=sourceEnergyStatistic_extension S b X F f hf
  have hc:=scaled_continuous_ray_L1_of_actual_smooth_L1 A S RH b gs ns
    (fun i => (ns i : ℝ)) (fun i => Nat.cast_nonneg _) mu hprob hSmooth f
  simpa only [hs,←hi] using hc


theorem all_genus_common_physical_measure
 {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G) (D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
 (b:HuangBump):
 ∃!nu:Measure ActualOperator.LowEnergy,
   (∀(gs ns:ℕ→ℕ),Tendsto ns atTop atTop→
     Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0)→
     CuspPhysicalLimitAt S gs ns nu) ∧
   (∀nu0:Measure ActualOperator.LowEnergy,
     CuspPhysicalLimitAt S (fun i=>i+3) (fun i=>(i+3)^2) nu0→nu=nu0):=by
 obtain ⟨ell,testBound,hEll,hTestBound,_ha,hTest⟩:=actual_bump_tests b
 let g0:ℕ→ℕ:=fun i=>i+3
 let n0:ℕ→ℕ:=fun i=>(i+3)^2
 have hg0:Tendsto g0 atTop atTop:=tendsto_add_atTop_nat 3
 have hn0:Tendsto n0 atTop atTop:=by
   apply tendsto_atTop_mono (fun i=>show g0 i ≤ n0 i from ?_) hg0
   dsimp only [g0,n0]
   nlinarith
 have hr0:Tendsto (fun i=>(g0 i:ℝ)/(n0 i:ℝ)) atTop (𝓝 0):=by
   have he:(fun i=>(g0 i:ℝ)/(n0 i:ℝ))=(fun i=>1/(g0 i:ℝ)):=by
     funext i
     have hp:(g0 i:ℝ) ≠ 0:=by dsimp only [g0];positivity
     dsimp only [g0,n0] at *
     push_cast
     field_simp
   rw [he]
   exact (tendsto_natCast_atTop_atTop.comp hg0).const_div_atTop 1
 have hprob:∀(gs ns:ℕ→ℕ),Tendsto ns atTop atTop→
   ∀ᶠi in atTop,IsProbabilityMeasure (wpProbability G (gs i) (ns i)):=by
   intro gs ns hn
   filter_upwards [hn.eventually_ge_atTop 3] with i hni
   exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) (by omega)
 obtain ⟨mu,hmu,_hUnique⟩:=all_genus_multiplier_radon
   A B W M D Top MI AC S RH g0 n0 hn0 hr0
   b ell testBound hEll hTestBound hTest
 let : IsLocallyFiniteMeasure mu:=hmu.2.1
 have hMuUpper:mu {x:AboveOne|huangMultiplierA b < x.val}=0:=
   multiplier_supported_upper_of_tests b mu (fun phi hp=>
     (hmu.2.2 phi).1.trans (cusp_upper_cutoff_value_zero S b g0 n0 phi hp))
 have hValue:∀(gs ns:ℕ→ℕ)(hn:Tendsto ns atTop atTop)
   (hr:Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))(phi:MultiplierTest),
   cuspMultiplierValue S b gs ns phi=cuspMultiplierValue S b g0 n0 phi:=by
   intro gs ns hn hr phi
   obtain ⟨_hc,m,hv,hi,hm⟩:=actual_smooth_spectral_Cauchy
     A B W M D Top MI AC S RH gs ns hn hr
     b phi (multiplier_test_exceptional phi) ell testBound hEll hTestBound hTest
   obtain ⟨_hc0,m0,hv0,hi0,hm0⟩:=actual_smooth_spectral_Cauchy
     A B W M D Top MI AC S RH g0 n0 hn0 hr0
     b phi (multiplier_test_exceptional phi) ell testBound hEll hTestBound hTest
   have he:m=m0:=tendsto_nhds_unique hv hv0
   have hmVal:cuspMultiplierValue S b gs ns phi=m:=
     (expectation_tendsto_of_L1 (fun i=>wpProbability G (gs i) (ns i)) _
       (hprob gs ns hn) hi m hm).limUnder_eq
   have hmVal0:cuspMultiplierValue S b g0 n0 phi=m0:=
     (expectation_tendsto_of_L1 (fun i=>wpProbability G (g0 i) (n0 i)) _
       (hprob g0 n0 hn0) hi0 m0 hm0).limUnder_eq
   exact hmVal.trans (he.trans hmVal0.symm)
 have hAll:∀(gs ns:ℕ→ℕ),Tendsto ns atTop atTop→
   Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0)→
   CuspPhysicalLimitAt S gs ns (physicalMeasure b mu):=by
   intro gs ns hn hr
   apply cusp_physical_limit_from_multiplier A S RH b gs ns mu hmu.2.1 hMuUpper (hprob gs ns hn)
   intro phi
   have hh:=all_genus_expectation_value A B W M D Top MI AC S RH gs ns hn hr b ell testBound hEll hTestBound hTest phi
   refine ⟨hh.2.1,?_⟩
   rw [(hmu.2.2 phi).1,←hValue gs ns hn hr phi]
   exact hh.2.2
 refine ⟨physicalMeasure b mu,⟨hAll,?_⟩,?_⟩
 · intro nu0 hnu0
   exact cusp_physical_limit_unique S g0 n0 (hprob g0 n0 hn0)
     (physicalMeasure b mu) nu0 (hAll g0 n0 hn0 hr0) hnu0
 · intro nu hnu
   exact cusp_physical_limit_unique S g0 n0 (hprob g0 n0 hn0)
     nu (physicalMeasure b mu) (hnu.1 g0 n0 hn0 hr0) (hAll g0 n0 hn0 hr0)


end WP.V5.AmbientPhysical
