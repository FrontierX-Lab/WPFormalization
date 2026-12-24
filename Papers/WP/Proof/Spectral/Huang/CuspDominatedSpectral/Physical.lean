import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.ContinuousSource
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Sequence
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.PhysicalMeasure

/-! Actual physical energy on the cusp normalization. The common Radon
measure is constructed, then all admissible sequences are proved to converge
to it. No family or limit property is supplied as normal data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.CuspDominated
open WP WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof SharpFirstMoment
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open PositiveDensityLimit PositiveDensityRadon PhysicalEnergy
open MeasureTheory Set Filter TopologicalSpace
open scoped _root_.Topology CompactlySupported
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- Precisely the original physical Cc spectral L1 conclusion, as a Prop
rather than a field or an assumed measure/law. -/
def CuspPhysicalLimitAt (S : SpectralGeometry H) (gs ns : ℕ → ℕ)
    (nu : Measure ActualOperator.LowEnergy) : Prop :=
  nu.Regular ∧ IsLocallyFiniteMeasure nu ∧
  ∀F : C_c(ActualOperator.LowEnergy,ℝ),
    (∀ᶠ i in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0)=>
      sourceEnergyStatistic S X F/(ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i=>∫X : G.Moduli (gs i) (ns i) (fun _=>0),
      |sourceEnergyStatistic S X F/(ns i : ℝ)-(∫e,F e ∂nu)|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)

lemma cusp_physical_limit_unique (S : SpectralGeometry H) (gs ns : ℕ → ℕ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (mu nu : Measure ActualOperator.LowEnergy)
    (hm : CuspPhysicalLimitAt S gs ns mu) (hn : CuspPhysicalLimitAt S gs ns nu) : mu=nu := by
  let : LocallyCompactSpace ActualOperator.LowEnergy:=
    (isLocallyClosed_Ico : IsLocallyClosed (Ico (0 : ℝ) (1/4))).locallyCompactSpace
  let : mu.Regular:=hm.1
  let : nu.Regular:=hn.1
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  exact L1_constant_unique (fun i=>wpProbability G (gs i) (ns i)) _ hprob
    (hm.2.2 F).1 (∫e,F e ∂mu) (∫e,F e ∂nu) (hm.2.2 F).2 (hn.2.2 F).2

lemma cusp_physical_limit_from_multiplier (S : SpectralGeometry H)
    {A : HuangCarrierGeometry G H} (RH : HuangSpectralRealization G H A S)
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
  have hc:=scaled_continuous_ray_L1_of_actual_smooth_L1 S RH b gs ns
    (fun i => (ns i : ℝ)) (fun i => Nat.cast_nonneg _) mu hprob hSmooth f
  simpa only [hs,←hi] using hc


variable (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC RH

/-- ONE physical measure before ALL genus/cusp sequences with diverging
genus and n/g. It is the actual source-spectral L1 limit, including tests
nonzero at physical energy zero. No absence of an endpoint atom is claimed. -/
theorem actual_cusp_common_physical_measure (b : HuangBump) : ∃! nu : Measure
    ActualOperator.LowEnergy, ∀ (gs ns : ℕ → ℕ),
      Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      CuspPhysicalLimitAt S gs ns nu := by
  let g0 : ℕ → ℕ := fun i => i+3
  let n0 : ℕ → ℕ := fun i => (i+3)^2
  have hg0 : Tendsto g0 atTop atTop := tendsto_add_atTop_nat 3
  have hd0 : Tendsto (fun i => (n0 i : ℝ) / (g0 i : ℝ)) atTop atTop := by
    have he : (fun i => (n0 i : ℝ) / (g0 i : ℝ)) = fun i => (g0 i : ℝ) := by
      funext i
      have hp : (g0 i : ℝ) ≠ 0 := by
        dsimp [g0]
        positivity
      dsimp only [n0, g0]
      push_cast
      field_simp
    rw [he]
    exact tendsto_natCast_atTop_atTop.comp hg0
  obtain ⟨mu, hmu, _hmuUnique⟩ := actual_cusp_continuous_multiplier_radon_L1 A B W D
    Top MI AC S RH g0 n0 hg0 hd0 b
  have hprob (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
      (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) : ∀ᶠ i in atTop,
          IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [eventual_cusp_domain gs ns hg hd] with i hi
    exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) hi.2.1
  have hAll : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      CuspPhysicalLimitAt S gs ns (physicalMeasure b mu) := by
    intro gs ns hg hd
    apply cusp_physical_limit_from_multiplier S RH b gs ns mu hmu.2.1 hmu.2.2.1
      (hprob gs ns hg hd)
    intro phi
    have h := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b phi
      (actual_finite_Q_reduction A B W S RH b phi (multiplier_test_exceptional phi))
    refine ⟨h.2.1, ?_⟩
    rw [hmu.2.2.2.1 phi, cusp_value_sequence_independent A B W D Top MI AC S RH
      g0 n0 gs ns hg0 hg hd0 hd b phi]
    exact h.2.2
  refine ⟨physicalMeasure b mu, hAll, ?_⟩
  intro nu hnu
  exact cusp_physical_limit_unique S g0 n0 (hprob g0 n0 hg0 hd0)
    nu (physicalMeasure b mu) (hnu g0 n0 hg0 hd0) (hAll g0 n0 hg0 hd0)

end WP.V5.Spectral.CuspDominated
