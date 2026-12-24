import Papers.WP.Proof.Spectral.Huang.CuspSpectralParameterEndpoint.Source

/-! The actual cusp-limit measure has the literal critical Omega
multiplier characterization. The SAME measure is identified by original
physical Cc-L1 uniqueness, with all bump/support data retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u v w z
namespace WP.V5.Spectral.CuspCritical
open WP WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.BorderedSource WP.V5.Task2.CriticalMoving
open CriticalCountProof CriticalMeanProof SharpFirstMoment
open PositiveDensityLimit PositiveDensityRadon PhysicalEnergy PhysicalFamily CuspDominated
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
  (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include B W D Top MI AC RH

/-- Internal identification from the produced actual source-spectral
property. The final theorem supplies this property from its true producer;
it is not a normal mean, measure or characterization field. -/
theorem same_cusp_measure_critical_characterization
    (nu : Measure ActualOperator.LowEnergy)
    (hnu : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      CuspPhysicalLimitAt S gs ns nu)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (psi : MultiplierTest) :
    Tendsto (fun Q : ℕ => WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional A.bordered
      (huangPolynomialTest b (Polynomial.X * shiftedChebyshevTruncation (huangMultiplierA b)
        (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ) * d.length)) atTop
      (𝓝 (∫ E : ActualOperator.LowEnergy, psi (energyToAboveOne b E) ∂nu)) := by
  let gs := referenceGenus
  let ns : ℕ → ℕ := fun i => (referenceGenus i)^2
  have hg : Tendsto gs atTop atTop := referenceGenus_tendsto
  have hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop := by
    have he : (fun i => (ns i : ℝ) / (gs i : ℝ)) = fun i => (gs i : ℝ) := by
      funext i
      have hp : (gs i : ℝ) ≠ 0 := by dsimp [gs, referenceGenus]; positivity
      dsimp only [ns, gs]
      push_cast
      rw [pow_two, mul_div_cancel_right₀ _ hp]
    rw [he]
    exact tendsto_natCast_atTop_atTop.comp hg
  have hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
    filter_upwards [eventual_cusp_domain gs ns hg hd] with i hi
    exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) hi.2.1
  obtain ⟨mu, hmu, _hmuUnique⟩ := actual_cusp_continuous_multiplier_radon_L1 A B W D
    Top MI AC S RH gs ns hg hd b
  have hSmooth : ∀ phi : SmoothRayTest,
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        exceptionalStatistic S b X phi / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |exceptionalStatistic S b X phi / (ns i : ℝ) - (∫ x : AboveOne, phi x ∂mu)|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
    intro phi
    have h := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b phi
      (actual_finite_Q_reduction A B W S RH b phi (multiplier_test_exceptional phi))
    simpa only [hmu.2.2.2.1 phi] using h.2
  have hphys := cusp_physical_limit_from_multiplier S RH b gs ns mu hmu.2.1 hmu.2.2.1
    hprob hSmooth
  have heq : nu = physicalMeasure b mu :=
    cusp_physical_limit_unique S gs ns hprob _ _ (hnu gs ns hg hd) hphys
  have hint : (∫ E : ActualOperator.LowEnergy, psi (energyToAboveOne b E) ∂nu) =
      cuspMultiplierValue S b gs ns psi := by
    rw [heq]
    exact (physicalMeasure_integral b mu hmu.2.2.1 (fun x : AboveOne => psi x.val)).trans
      (hmu.2.2.2.1 psi)
  obtain ⟨d0, _hc, m, hm, hi, hlim⟩ := actual_smooth_spectral_Cauchy_from_finite_Q
    A B W D Top MI AC S gs ns hg hd b psi (multiplier_test_exceptional psi)
    (actual_finite_Q_reduction A B W S RH b psi (multiplier_test_exceptional psi))
  have hvalue := actual_expectation_tendsto_cusp_value A B W D Top MI AC S gs ns hg hd b psi
    (actual_finite_Q_reduction A B W S RH b psi (multiplier_test_exceptional psi))
  have hmval : m = cuspMultiplierValue S b gs ns psi :=
    L1_constant_unique (fun i => wpProbability G (gs i) (ns i)) _ hprob hi m
      (cuspMultiplierValue S b gs ns psi) hlim hvalue.2.2
  rw [hint, ← hmval]
  exact hm.congr (fun Q => critical_approximation_cutoff_independent A b d0 d psi Q)

/-- ONE actual finite-density family and ONE physical cusp measure have
both their true source limits, the actual rescaled vague endpoint, and the
literal critical Omega multiplier formula for ALL bump/d/test data. -/
theorem actual_physical_endpoint_with_critical_characterization
    (hGraph : Wrappers.SourceGraphCertificates W) (b0 : HuangBump) :
    ∃ nu : PositiveDensity → Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
    ∃ nuInf : Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      Continuous nu ∧ ActualFamilyProperty A B W hGraph nu ∧
      (∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
        Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
        CuspPhysicalLimitAt S gs ns nuInf.toMeasure) ∧
      Tendsto (fun lam : PositiveDensity =>
        Probability.LocallyFiniteRadonMeasure.scale ActualOperator.LowEnergy
          (NNReal.mk ((lam.val)⁻¹) (inv_nonneg.mpr lam.property.le)) (nu lam))
        atTop (𝓝 nuInf) ∧
      ∀ (b : HuangBump) (d : HuangPolynomialData G H A b) (psi : MultiplierTest),
        Tendsto (fun Q : ℕ => WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional A.bordered
          (huangPolynomialTest b (Polynomial.X * shiftedChebyshevTruncation (huangMultiplierA b)
            (testQuotient psi) (Q+1))) (((Q+1 : ℕ) : ℝ) * d.length)) atTop
          (𝓝 (∫ E : ActualOperator.LowEnergy, psi (energyToAboveOne b E) ∂nuInf.toMeasure)) := by
  obtain ⟨nu, nuInf, hcont, hActual, hInf, hEnd⟩ :=
    CuspEndpoint.actual_physical_cusp_parameter_endpoint A B W D Top MI AC S RH hGraph b0
  refine ⟨nu, nuInf, hcont, hActual, hInf, hEnd, ?_⟩
  intro b d psi
  exact same_cusp_measure_critical_characterization A B W D Top MI AC S RH
    nuInf.toMeasure hInf b d psi

end WP.V5.Spectral.CuspCritical
