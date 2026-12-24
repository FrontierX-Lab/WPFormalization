import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.CuspTransferLimit
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Measure

/-! The (V.9) trace statistic on the same actual closed operator used by
the universal cusp measure in Theorem 19.3. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter MeasureTheory Set
open scoped Topology CompactlySupported
universe u v w z

namespace WP.V5.AmbientFiniteQ

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Stage1.OrbitalEndpoint
open CriticalCountProof CriticalMeanProof PositiveDensityLimit PositiveDensityRadon PhysicalEnergy
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.PartialSpectral

/-- The physical-energy readout of a compact smooth multiplier test. Its
support on [0, 1/4) is compact because the multiplier coordinate is a
closed embedding into (1, infinity). -/
def cuspMultiplierEnergyTest (b : HuangBump) (ψ : MultiplierTest) :
    C_c(ActualOperator.LowEnergy, ℝ) where
  toFun := fun e => ψ (energyToAboveOne b e)
  continuous_toFun := (smoothRestriction ψ).continuous.comp
    (energyToAboveOne_isClosedEmbedding b).continuous
  hasCompactSupport' := by
    let f := smoothRestriction ψ
    apply exists_compact_iff_hasCompactSupport.mp
    refine ⟨energyToAboveOne b ⁻¹' tsupport f,
      (energyToAboveOne_isClosedEmbedding b).isCompact_preimage f.hasCompactSupport, ?_⟩
    intro e he
    change f (energyToAboveOne b e) = 0
    exact image_eq_zero_of_notMem_tsupport he

theorem sourceEnergyStatistic_multiplier_test
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (S : SpectralGeometry H) (b : HuangBump) (ψ : MultiplierTest)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    sourceEnergyStatistic S X (cuspMultiplierEnergyTest b ψ) =
      exceptionalStatistic S b X ψ := by
  have hψ : rayZeroExtend (smoothRestriction ψ) = (ψ : ℝ → ℝ) := by
    funext x
    by_cases hx : 1 < x
    · exact rayZeroExtend_apply (smoothRestriction ψ) ⟨x,hx⟩
    · simp only [rayZeroExtend, dite_eq_right hx, ψ.zero_on_compl hx, Pi.zero_apply]
  rw [← sourceEnergyStatistic_extension S b X (cuspMultiplierEnergyTest b ψ)
    (smoothRestriction ψ) (fun _ => rfl), hψ]

/-- The estimate (V.9) for the literal positive full-multiplicity spectrum
of the closed Laplacian. Every stable source uses that same operator and
uncapped multiplier on [0, 1/4), and unstable finite prefixes are irrelevant. -/
theorem actual_closed_operator_cusp_spectral_transfer_limsup
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
    (AC : AmbientCurveCompatibility A Top)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W) (b : HuangBump) (ψ : MultiplierTest) :
    ∃ L C c : ℝ, 1 ≤ L ∧ 1 ≤ C ∧ 0 < c ∧
      ∀ (Q : ℕ), 1 ≤ Q → ∀ (p : Polynomial ℝ) (e : ℝ),
        0 ≤ e → (Polynomial.X*p).natDegree ≤ Q →
        (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x - testQuotient ψ x| ≤ e) →
        limsup (fun gn : ℕ × ℕ => if hs : WP.Stable gn.1 gn.2 then
          ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
            |(∫ E, cuspMultiplierEnergyTest b ψ E
                ∂ActualOperator.lowEnergyMeasure (sourceLift W gn.1 gn.2 hs X).group
                  (hGraph gn.1 gn.2 hs X)) / (gn.2 : ℝ) -
              criticalOrbitalFunctional M
                (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*L)|
              ∂wpProbability G gn.1 gn.2 else 0) cuspDominatedWPFilter ≤
          C*((1+(Q : ℝ)^2)*e + Real.exp (-c*(Q : ℝ))) := by
  obtain ⟨L,C,c,hL,hC,hc',hbound⟩ := actual_cusp_spectral_transfer_limsup
    A B W D.slices M D.native Top MI AC S RH b ψ (multiplier_test_exceptional ψ)
  refine ⟨L,C,c,hL,hC,hc',?_⟩
  intro Q hQ p e he hdeg happrox
  let val := criticalOrbitalFunctional M (huangPolynomialTest b (Polynomial.X*p)) ((Q : ℝ)*L)
  have hn : Tendsto Prod.snd cuspDominatedWPFilter atTop := by
    unfold cuspDominatedWPFilter
    exact tendsto_comap.mono_left inf_le_left
  have heq : (fun gn : ℕ × ℕ => if hs : WP.Stable gn.1 gn.2 then
      ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
        |(∫ E, cuspMultiplierEnergyTest b ψ E
            ∂ActualOperator.lowEnergyMeasure (sourceLift W gn.1 gn.2 hs X).group
              (hGraph gn.1 gn.2 hs X)) / (gn.2 : ℝ) - val|
          ∂wpProbability G gn.1 gn.2 else 0) =ᶠ[cuspDominatedWPFilter]
      (fun gn => ∫ X : G.Moduli gn.1 gn.2 (fun _ => 0),
        |exceptionalStatistic S b X ψ / (gn.2 : ℝ) - val| ∂wpProbability G gn.1 gn.2) := by
    filter_upwards [hn.eventually_ge_atTop 3] with gn hgn
    have hs : WP.Stable gn.1 gn.2 := by
      change 3 ≤ gn.2 at hgn
      unfold WP.Stable
      omega
    simp only [dite_eq_left hs,
      WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph,
      sourceEnergyStatistic_multiplier_test]
  have hlim := congrArg (fun F : Filter ℝ => F.limsSup) (Filter.map_congr heq)
  exact hlim.le.trans (hbound Q hQ p e he hdeg happrox)

end WP.V5.AmbientFiniteQ
