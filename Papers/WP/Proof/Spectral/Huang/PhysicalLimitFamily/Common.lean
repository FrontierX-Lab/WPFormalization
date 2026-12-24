import Papers.WP.Proof.Spectral.Huang.FullMultiplicity.PhysicalActual
import Papers.WP.Proof.Spectral.Huang.PositiveDensitySequence.Sequence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PhysicalFamily
open WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit PositiveDensityRadon PositiveDensitySequence PhysicalEnergy
open MeasureTheory Set Filter TopologicalSpace
open scoped _root_.Topology CompactlySupported
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}

/-- Precisely the original physical Cc spectral L1 conclusion, as a Prop
rather than a field or an assumed measure/law. -/
def PhysicalLimitAt (S:SpectralGeometry H)(gs ns:ℕ→ℕ)
    (nu:Measure ActualOperator.LowEnergy) : Prop :=
  nu.Regular ∧ IsLocallyFiniteMeasure nu ∧
  ∀F:C_c(ActualOperator.LowEnergy,ℝ),
    (∀ᶠ i in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
      sourceEnergyStatistic S X F/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
      |sourceEnergyStatistic S X F/(gs i:ℝ)-(∫e,F e ∂nu)|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)

lemma physical_limit_unique (S:SpectralGeometry H)(gs ns:ℕ→ℕ)
    (hprob:∀ᶠ i in atTop,IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (mu nu:Measure ActualOperator.LowEnergy)
    (hm:PhysicalLimitAt S gs ns mu)(hn:PhysicalLimitAt S gs ns nu) : mu=nu := by
  let : LocallyCompactSpace ActualOperator.LowEnergy:=
    (isLocallyClosed_Ico:IsLocallyClosed (Ico (0:ℝ) (1/4))).locallyCompactSpace
  let : mu.Regular:=hm.1
  let : nu.Regular:=hn.1
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  exact L1_constant_unique (fun i=>wpProbability G (gs i) (ns i)) _ hprob
    (hm.2.2 F).1 (∫e,F e ∂mu) (∫e,F e ∂nu) (hm.2.2 F).2 (hn.2.2 F).2

lemma physical_limit_from_multiplier (S:SpectralGeometry H)
    {A:HuangCarrierGeometry G H}(RH:HuangSpectralRealization G H A S)
    (b:HuangBump)(gs ns:ℕ→ℕ)(mu:Measure AboveOne)
    (hmLocal:IsLocallyFiniteMeasure mu)
    (hsupport:mu {x:AboveOne | huangMultiplierA b < x.val}=0)
    (hprob:∀ᶠ i in atTop,IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (hSmooth:∀phi:SmoothRayTest,
      (∀ᶠ i in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
        exceptionalStatistic S b X phi/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
        |exceptionalStatistic S b X phi/(gs i:ℝ)-(∫x:AboveOne,phi x ∂mu)|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)) :
    PhysicalLimitAt S gs ns (physicalMeasure b mu) := by
  let : IsLocallyFiniteMeasure mu:=hmLocal
  refine ⟨physicalMeasure_regular b mu,physicalMeasure_locally_finite b mu,?_⟩
  intro F
  obtain ⟨f,hf⟩:=physical_continuous_test_extension b F
  have hi:(∫e,F e ∂physicalMeasure b mu)=(∫x:AboveOne,f x ∂mu):=by
    have h:=physicalMeasure_integral b mu hsupport (f:AboveOne→ℝ)
    have he:(fun e:ActualOperator.LowEnergy=>f (energyToAboveOne b e))=(F:ActualOperator.LowEnergy→ℝ):=funext hf
    rw [he] at h
    exact h
  have hs (g n:ℕ)(X:G.Moduli g n (fun _=>0)):=sourceEnergyStatistic_extension S b X F f hf
  have hc:=continuous_ray_L1_of_actual_smooth_L1 S RH b gs ns mu hprob hSmooth f
  simpa only [hs,←hi] using hc

variable (G)(H)(A:HuangCarrierGeometry G H)(S:SpectralGeometry H)
  (RH:HuangSpectralRealization G H A S)
  (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W:WP.V5.Local.WPSource.ClassicalWPSource B)
  (D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
include G H A S RH B W D

/-- Physical energy removes the multiplier and retains ONE common measure
along two arbitrary admissible genus/cusp sequences at the SAME density. -/
theorem common_physical_source_limit (gs1 ns1 gs2 ns2:ℕ→ℕ)
    (hg1:Tendsto gs1 atTop atTop)(hg2:Tendsto gs2 atTop atTop)
    (lam:ℝ)(hlam:0 < lam)
    (hd1:Tendsto (fun i=>(ns1 i:ℝ)/(gs1 i:ℝ)) atTop (𝓝 lam))
    (hd2:Tendsto (fun i=>(ns2 i:ℝ)/(gs2 i:ℝ)) atTop (𝓝 lam))
    (hOrb1:actualOrbitalL1Target G H A gs1 ns1 lam)
    (hOrb2:actualOrbitalL1Target G H A gs2 ns2 lam)(b:HuangBump) :
    ∃nu:Measure ActualOperator.LowEnergy,
      PhysicalLimitAt S gs1 ns1 nu ∧ PhysicalLimitAt S gs2 ns2 nu := by
  obtain ⟨mu,hmu,_hUnique⟩:=source_actual_continuous_multiplier_radon_L1 G H A S RH B W D
    gs1 ns1 hg1 lam hlam hd1 hOrb1 b
  have hsm (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
      (hd:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
      (hOrb:actualOrbitalL1Target G H A gs ns lam) :
      ∀phi:SmoothRayTest,
        (∀ᶠ i in atTop,Integrable (fun X:G.Moduli (gs i) (ns i) (fun _=>0)=>
          exceptionalStatistic S b X phi/(gs i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
        Tendsto (fun i=>∫X:G.Moduli (gs i) (ns i) (fun _=>0),
          |exceptionalStatistic S b X phi/(gs i:ℝ)-(∫x:AboveOne,phi x ∂mu)|
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
    intro phi
    have h:=actual_expectation_tendsto_multiplier_value G H A S RH B W D
      gs ns hg lam hlam hd hOrb b phi
    refine ⟨h.2.1,?_⟩
    rw [hmu.2.2.2.1 phi,multiplier_value_sequence_independent G H A S RH B W D
      gs1 ns1 gs ns hg1 hg lam hlam hd1 hd hOrb1 hOrb b phi]
    exact h.2.2
  refine ⟨physicalMeasure b mu,?_,?_⟩
  · exact physical_limit_from_multiplier S RH b gs1 ns1 mu hmu.2.1 hmu.2.2.1
      (eventual_actual_wp_probability G gs1 ns1 hg1 lam hlam hd1) (hsm gs1 ns1 hg1 hd1 hOrb1)
  · exact physical_limit_from_multiplier S RH b gs2 ns2 mu hmu.2.1 hmu.2.2.1
      (eventual_actual_wp_probability G gs2 ns2 hg2 lam hlam hd2) (hsm gs2 ns2 hg2 hd2 hOrb2)

end WP.V5.Spectral.PhysicalFamily
