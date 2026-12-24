import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.Measure
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Measure
import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Complete
import Papers.WP.Proof.Spectral.Huang.AmbientPhysical.Continuous
import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.PhysicalActual
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Physical

/-! Actual finite-positive-density physical spectrum on the normal ambient source.
ONE physical family is produced from the proved original orbital L1 and the
actual closed-operator multiplicity dictionary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology CompactlySupported
universe u v w z
namespace WP.V5.Spectral.AmbientPositive
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit PositiveDensityRadon
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving
open WP.V5.AmbientPhysical CuspDominated PhysicalEnergy PhysicalFamily MeasureTheory Set Filter

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}

lemma positive_physical_limit_from_multiplier (A : AmbientRealization H) (S : SpectralGeometry H)
    (RH : AmbientSpectralRealization A S)
    (b : HuangBump) (gs ns : ℕ → ℕ) (mu : Measure AboveOne)
    (hmLocal : IsLocallyFiniteMeasure mu)
    (hsupport : mu {x : AboveOne | huangMultiplierA b < x.val} = 0)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (hSmooth : ∀ phi : SmoothRayTest,
      (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0)=>
        exceptionalStatistic S b X phi/(gs i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i=>∫X : G.Moduli (gs i) (ns i) (fun _=>0),
        |exceptionalStatistic S b X phi/(gs i : ℝ)-(∫x : AboveOne,phi x ∂mu)|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)) : PhysicalLimitAt S gs ns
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
    (fun i => (gs i : ℝ)) (fun i => Nat.cast_nonneg _) mu hprob hSmooth f
  simpa only [hs,←hi] using hc



/-- ONE physical measure at one positive density, before ALL admissible
sequences. Its construction consumes the proved original orbital L1. -/
theorem positive_common_physical_measure
 (A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
 (lam:PositiveDensity)(b:HuangBump):
 ∃!nu:Measure ActualOperator.LowEnergy,
   ∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
     Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val)→PhysicalLimitAt S gs ns nu:=by
 obtain ⟨ell,testBound,hEll,hTestBound,_ha,hTest⟩:=actual_bump_tests b
 let g0:ℕ→ℕ:=referenceGenus
 let n0:ℕ→ℕ:=referenceCusps lam
 have hg0:Tendsto g0 atTop atTop:=referenceGenus_tendsto
 have hd0:Tendsto (fun i=>(n0 i:ℝ)/(g0 i:ℝ)) atTop (𝓝 lam.val):=reference_density_tendsto lam
 obtain ⟨mu,hmu,_hUnique⟩:=positive_multiplier_radon
   A B W M D Top MI AC S RH g0 n0 hg0 lam.val lam.property hd0
   b ell testBound hEll hTestBound hTest
 let : IsLocallyFiniteMeasure mu:=hmu.2.1
 have hMuUpper:mu {x:AboveOne|huangMultiplierA b < x.val}=0:=
   represented_multiplier_supported_upper S b g0 n0 mu (fun phi=>(hmu.2.2 phi).1)
 have hAll:∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
   Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val)→
   PhysicalLimitAt S gs ns (physicalMeasure b mu):=by
   intro gs ns hg hd
   apply positive_physical_limit_from_multiplier A S RH b gs ns mu hmu.2.1 hMuUpper
     (eventual_actual_wp_probability G gs ns hg lam.val lam.property hd)
   intro phi
   have hh:=positive_expectation_value A B W M D Top MI AC S RH gs ns hg lam.val lam.property hd
     b ell testBound hEll hTestBound hTest phi
   have hv:(∫x:AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi:=
     (hmu.2.2 phi).1.trans (positive_value_sequence_independent
       A B W M D Top MI AC S RH g0 n0 hg0 lam.val lam.property hd0
       b ell testBound hEll hTestBound hTest gs ns hg hd phi)
   exact ⟨hh.2.1,by simpa only [hv] using hh.2.2⟩
 refine ⟨physicalMeasure b mu,hAll,?_⟩
 intro nu hnu
 exact physical_limit_unique S g0 n0
   (eventual_actual_wp_probability G g0 n0 hg0 lam.val lam.property hd0)
   nu (physicalMeasure b mu) (hnu g0 n0 hg0 hd0) (hAll g0 n0 hg0 hd0)

/-- Sequence-independent normal-source physical family, with no multiplier
or requested limit field in its output characterization. -/
theorem positive_source_family
 (A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)(b:HuangBump):
 ∃!nu:PositiveDensity→Measure ActualOperator.LowEnergy,PhysicalFamilyProperty S nu:=by
 have hex:∀lam:PositiveDensity,∃nu:Measure ActualOperator.LowEnergy,
   ∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
     Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val)→PhysicalLimitAt S gs ns nu:=by
   intro lam
   obtain ⟨nu,hnu,_hUnique⟩:=positive_common_physical_measure A B W M D Top MI AC S RH lam b
   exact ⟨nu,hnu⟩
 choose nu hnu using hex
 refine ⟨nu,hnu,?_⟩
 intro mu hmu
 funext lam
 exact physical_limit_unique S referenceGenus (referenceCusps lam)
   (eventual_actual_wp_probability G _ _ referenceGenus_tendsto lam.val lam.property
     (reference_density_tendsto lam)) (mu lam) (nu lam)
   (hmu lam _ _ referenceGenus_tendsto (reference_density_tendsto lam))
   (hnu lam _ _ referenceGenus_tendsto (reference_density_tendsto lam))

/-- Output property on the literal actual closed operator. This is a Prop
being proved below, never a normal source field or assumed desired law. -/
def AmbientActualFamilyProperty
 (A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)(hGraph:Wrappers.SourceGraphCertificates W)
 (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy):Prop:=
  ∀(lam:PositiveDensity)(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→
    Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val)→
    ∀F:C_c(ActualOperator.LowEnergy,ℝ),
      (∀ᶠi in atTop,∀hs:WP.Stable (gs i) (ns i),
        Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
          (∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W (gs i) (ns i) hs X).group
            (hGraph (gs i) (ns i) hs X))/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
      ∀eps:ℝ,0<eps→∀ᶠi in atTop,∀hs:WP.Stable (gs i) (ns i),
        (∫X:G.Moduli (gs i) (ns i) (fun _=>0),
          |(∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W (gs i) (ns i) hs X).group
            (hGraph (gs i) (ns i) hs X))/(gs i:ℝ)-(∫e,F e ∂(nu lam).toMeasure)|
          ∂wpProbability G (gs i) (ns i))<eps

/-- The original Omega-polynomial spectral characterization, now depending
only on the normal bordered family and the physical output measures. -/
def AmbientCharacterization (M:HuangBorderedModuliFamily.{u,v,w} G)
 (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy):Prop:=
 ∀(b:HuangBump)(L testBound:ℝ),1≤L→0≤testBound→
   (∀j:ℕ,1≤j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)→
   ∀(lam:PositiveDensity)(psi:MultiplierTest),
   Tendsto (fun Q:ℕ=>WP.V5.Stage1.PositiveFunctional.orbitalFunctional M lam.val
     (huangPolynomialTest b (Polynomial.X*WP.V5.Task2.CriticalMoving.shiftedChebyshevTruncation
       (huangMultiplierA b) (testQuotient psi) (Q+1))) (((Q+1:ℕ):ℝ)*L))
     atTop (𝓝 (∫E:ActualOperator.LowEnergy,psi (energyToAboveOne b E) ∂(nu lam).toMeasure))

section Actual
variable (A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)(S:SpectralGeometry H)
 (RH:AmbientSpectralRealization A S)(hGraph:Wrappers.SourceGraphCertificates W)
include RH
lemma normal_source_to_actual
 (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
 (hnu:PhysicalFamilyProperty S (fun lam=>(nu lam).toMeasure)):
 AmbientActualFamilyProperty A B W hGraph nu:=by
 intro lam gs ns hg hd F
 have h:=(hnu lam gs ns hg hd).2.2 F
 constructor
 · filter_upwards [h.1] with i hi hs
   simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
 · intro eps heps
   filter_upwards [(tendsto_order.1 h.2).2 eps heps] with i hi hs
   simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi
lemma normal_actual_to_source
 (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
 (hnu:AmbientActualFamilyProperty A B W hGraph nu):
 PhysicalFamilyProperty S (fun lam=>(nu lam).toMeasure):=by
 intro lam gs ns hg hd
 refine ⟨(nu lam).regular,(nu lam).locallyFinite,?_⟩
 intro F
 obtain ⟨hI,hL⟩:=hnu lam gs ns hg hd F
 have hstable:∀ᶠi in atTop,WP.Stable (gs i) (ns i):=by
   filter_upwards [hg.eventually_ge_atTop 2] with i hi
   unfold WP.Stable
   omega
 constructor
 · filter_upwards [hstable,hI] with i hs hi
   simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi hs
 · apply tendsto_order.2
   constructor
   · intro c hc
     exact Eventually.of_forall (fun i=>hc.trans_le (integral_nonneg (fun _=>abs_nonneg _)))
   · intro eps heps
     filter_upwards [hstable,hL eps heps] with i hs hi
     simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hi hs

/-- COMPLETE finite-positive-density physical endpoint on the actual SAME
operator with ALL positive complex multiplicity. Normal common source data
only; no HCG/orbital/mean/limit/positivity/UI/law premise. Endpoint energy 0
is retained, including Cc tests nonzero there. -/
theorem actual_positive_density_continuous_CcL1
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)(b:HuangBump):
 ∃!nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
   Continuous nu ∧ AmbientActualFamilyProperty A B W hGraph nu ∧
   ∀(F:C_c(ActualOperator.LowEnergy,ℝ))(K:Set PositiveDensity),IsCompact K→
     ∀eps:ℝ,0<eps→∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,∀hs:WP.Stable g n,
       ∀lam∈K,(n:ℝ)/(g:ℝ)=lam.val→
       (∫X:G.Moduli g n (fun _=>0),
         |(∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group
           (hGraph g n hs X))/(g:ℝ)-(∫e,F e ∂(nu lam).toMeasure)|
         ∂wpProbability G g n)<eps:=by
 obtain ⟨nu,hnu,hUnique⟩:=positive_source_family A B W M D Top MI AC S RH b
 let rho:=radonFamily S nu hnu
 have hrho:PhysicalFamilyProperty S (fun lam=>(rho lam).toMeasure):=hnu
 refine ⟨rho,⟨radonFamily_continuous S nu hnu,
   normal_source_to_actual A B W S RH hGraph rho hrho,?_⟩,?_⟩
 · intro F K hK eps heps
   obtain ⟨N,hN,hbound⟩:=physical_family_Cc_compact_uniform S nu hnu F K hK eps heps
   refine ⟨N,hN,?_⟩
   intro g hg n hs lam hlam heq
   simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph,energyError,rho,radonFamily] using
     hbound g hg n lam hlam heq
 · intro rho' hrho'
   have he:(fun lam=>(rho' lam).toMeasure)=nu:=
     hUnique _ (normal_actual_to_source A B W S RH hGraph rho' hrho'.2.1)
   funext lam
   apply radon_measure_ext
   exact congrFun he lam

/-- The same actual physical family has the paper's Omega-polynomial
characterization for EVERY admissible multiplier and common support bound.
This is a proved output, with no pre-specified limiting measure or mean. -/
theorem normal_same_family_characterization
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)
 (nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
 (hnu:AmbientActualFamilyProperty A B W hGraph nu):AmbientCharacterization M nu:=by
 intro b L testBound hL hTestBound hTest lam psi
 let gs:=referenceGenus
 let ns:=referenceCusps lam
 have hg:Tendsto gs atTop atTop:=referenceGenus_tendsto
 have hd:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam.val):=reference_density_tendsto lam
 have hp:=eventual_actual_wp_probability G gs ns hg lam.val lam.property hd
 obtain ⟨mu,hmu,_⟩:=positive_multiplier_radon A B W M D Top MI AC S RH
   gs ns hg lam.val lam.property hd b L testBound hL hTestBound hTest
 let : IsLocallyFiniteMeasure mu:=hmu.2.1
 have hs:mu {x:AboveOne|huangMultiplierA b<x.val}=0:=
   represented_multiplier_supported_upper S b gs ns mu (fun phi=>(hmu.2.2 phi).1)
 have hsm:∀phi:SmoothRayTest,
   (∀ᶠi in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
     exceptionalStatistic S b X phi/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
   Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
     |exceptionalStatistic S b X phi/(gs i:ℝ)-(∫x:AboveOne,phi x ∂mu)|
     ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0):=by
   intro phi
   have hh:=positive_expectation_value A B W M D Top MI AC S RH
     gs ns hg lam.val lam.property hd b L testBound hL hTestBound hTest phi
   simpa only [(hmu.2.2 phi).1] using hh.2
 have hphys:=positive_physical_limit_from_multiplier A S RH b gs ns mu hmu.2.1 hs hp hsm
 have heq:(nu lam).toMeasure=physicalMeasure b mu:=physical_limit_unique S gs ns hp _ _
   (normal_actual_to_source A B W S RH hGraph nu hnu lam gs ns hg hd) hphys
 have hint:(∫E:ActualOperator.LowEnergy,psi (energyToAboveOne b E) ∂(nu lam).toMeasure)=
     multiplierValue S b gs ns psi:=by
   rw [heq]
   exact (physicalMeasure_integral b mu hs (fun x:AboveOne=>psi x.val)).trans (hmu.2.2 psi).1
 obtain ⟨_hc,m,hm,hi,hlim⟩:=positive_smooth_spectral_Cauchy Top A AC B W M D MI S RH
   gs ns hg lam.val lam.property hd b psi (multiplier_test_exceptional psi) L testBound hL hTestBound hTest
 have hvalue:=positive_expectation_value A B W M D Top MI AC S RH
   gs ns hg lam.val lam.property hd b L testBound hL hTestBound hTest psi
 have hmval:m=multiplierValue S b gs ns psi:=L1_constant_unique
   (fun i=>wpProbability G (gs i) (ns i)) _ hp hi m (multiplierValue S b gs ns psi) hlim hvalue.2.2
 rw [hint,←hmval]
 exact hm

/-- One and the SAME actual vaguely continuous family has ALL physical
Cc-L1 limits, compact-positive-density uniformity and the original Omega
characterization. No zero-atom assertion is bundled here. -/
theorem actual_positive_density_with_characterization
 (M:HuangBorderedModuliFamily.{u,v,w} G)(D:ClassicalBorderedWPSource W M)
 (Top:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H Top)
 (AC:AmbientCurveCompatibility A Top)(b:HuangBump):
 ∃!nu:PositiveDensity→WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
   (Continuous nu ∧ AmbientActualFamilyProperty A B W hGraph nu ∧
   ∀(F:C_c(ActualOperator.LowEnergy,ℝ))(K:Set PositiveDensity),IsCompact K→
     ∀eps:ℝ,0<eps→∃N:ℕ,3≤N ∧∀g:ℕ,N≤g→∀n:ℕ,∀hs:WP.Stable g n,
       ∀lam∈K,(n:ℝ)/(g:ℝ)=lam.val→
       (∫X:G.Moduli g n (fun _=>0),
         |(∫e,F e ∂ActualOperator.lowEnergyMeasure (Wrappers.sourceLift W g n hs X).group
           (hGraph g n hs X))/(g:ℝ)-(∫e,F e ∂(nu lam).toMeasure)|
         ∂wpProbability G g n)<eps) ∧ AmbientCharacterization M nu:=by
 obtain ⟨nu,hnu,hUnique⟩:=actual_positive_density_continuous_CcL1 A B W S RH hGraph M D Top MI AC b
 refine ⟨nu,⟨hnu,normal_same_family_characterization A B W S RH hGraph M D Top MI AC nu hnu.2.1⟩,?_⟩
 intro mu hmu
 exact hUnique mu hmu.1

end Actual
end WP.V5.Spectral.AmbientPositive
