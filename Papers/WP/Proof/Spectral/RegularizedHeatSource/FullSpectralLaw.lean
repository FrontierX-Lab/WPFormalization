import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedLowEnergyRestriction
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonHeatLimit

/-! Theorem 19.4 on the original WP source. A single canonical measure
family gives compact tests, the heat transform and the subquarter laws. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.JointCompletion
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral WP.V5.Spectral.AmbientPositive
open WP.V5.Spectral.PhysicalFamily WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedGeometric
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- Theorem 19.4, including the signed vague topology, both original low
laws, the unshifted full-energy trace, and all compact-time derivatives. -/
theorem theorem19_4_actual_full_regularized_spectral_law
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S) (b : HuangBump) :
    ∃ (m : ℝ≥0 → LocallyFiniteSignedRadonMeasure ℝ≥0)
      (J : ℝ≥0 → RadonDifferencePair ℝ≥0)
      (ν : PositiveDensity → LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
      (νInf : LocallyFiniteRadonMeasure ActualOperator.LowEnergy),
      Continuous[NNReal.instTopologicalSpace,
        (inferInstance : UniformSpace (LocallyFiniteSignedRadonMeasure ℝ≥0)).toTopologicalSpace] m ∧
      AmbientCharacterization M ν ∧ AmbientCuspCharacterization.CuspCharacterization M νInf ∧
      (∀ θ, LocallyFiniteSignedRadonMeasure.ofDifference _ (J θ) = m θ ∧
        (J θ).1.toMeasure ⟂ₘ (J θ).2.toMeasure ∧
        (J θ).1.toMeasure {0} = 0 ∧ (J θ).2.toMeasure {0} = 0 ∧
        restrictSignedLowQuarter (m θ) = lowEnergyPositiveAsSigned
          (if h : 0 < (θ:ℝ) then LocallyFiniteRadonMeasure.scale _ θ (ν ⟨(θ:ℝ)⁻¹,inv_pos.mpr h⟩) else νInf)) ∧
      (∀ (θ : ℝ≥0) (z : ℂ), 0<z.re →
        ∃ O : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R z) atTop (𝓝 O) ∧
          Integrable (fun x : ℝ≥0 => heatTest z x) (J θ).1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => heatTest z x) (J θ).2.toMeasure ∧
          ((∫ x : ℝ≥0, heatTest z x ∂(J θ).1.toMeasure)-
            (∫ x : ℝ≥0, heatTest z x ∂(J θ).2.toMeasure)) = wpRegularizedHeatLimit M θ z ∧
          wpRegularizedHeatLimit M θ z = (((2*Real.pi*(1+2*(θ:ℝ))):ℝ):ℂ)*hyperbolicPlaneHeatDensity z + O) ∧
      ∀ (gs ns : ℕ → ℕ), Tendsto ns atTop atTop → ∀ θ : ℝ≥0,
        Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 (θ:ℝ)) →
        (∀ F : C_c(ℝ≥0,ℝ),
          Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
            |actualWpCompactSigned W hGraph E hE X F/(ns i:ℝ) -
              LocallyFiniteSignedRadonMeasure.pairing _ (m θ) F| ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)) ∧
        (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 0<z.re) → ∀ q : ℕ,
          Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
            sSup ((fun z => ‖iteratedDeriv q (fun w => actualWpRegularizedHeat W hGraph E hE X w/(ns i:ℂ)) z -
              iteratedDeriv q (wpRegularizedHeatLimit M θ) z‖) '' K) ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)) := by
  obtain ⟨m,hm,hPair⟩ := exists_wp_signed_radon_vaguely_continuous_family W hGraph E hE T MI AC D.slices M D.native
  obtain ⟨ν,νInf,hν,hInf,hZeroInf,hZero,hR⟩ := canonical_signed_below_quarter_restriction W hGraph E hE T MI AC M D S RH b
  have hJ (θ : ℝ≥0) : ∃ j : RadonDifferencePair ℝ≥0, j.1.toMeasure ⟂ₘ j.2.toMeasure ∧
      (∀ F : C_c(ℝ≥0,ℝ), radonDifferencePairing _ j F = wpCompactSignedLimit M θ F) ∧
      (∀ z : ℂ, 0<z.re →
        Integrable (fun x : ℝ≥0 => heatTest z x) j.1.toMeasure ∧
        Integrable (fun x : ℝ≥0 => heatTest z x) j.2.toMeasure ∧
        ((∫ x : ℝ≥0, heatTest z x ∂j.1.toMeasure)-(∫ x : ℝ≥0, heatTest z x ∂j.2.toMeasure)) =
          wpRegularizedHeatLimit M θ z) := by
    obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ θ.property
    exact actual_wp_signed_radon_limit_heat_transform W hGraph E hE T MI AC D.slices M D.native gs ns hn θ θ.property hRate
  choose J hJsing hJpair hJheat using hJ
  refine ⟨m,J,ν,νInf,hm,hν,hInf,?_,?_,?_⟩
  · intro θ
    have hEq : LocallyFiniteSignedRadonMeasure.ofDifference _ (J θ) = m θ :=
      LocallyFiniteSignedRadonMeasure.pairing_ext _ _ (fun F => (hJpair θ F).trans (hPair θ F).symm)
    have hRes := hR θ (m θ) (hPair θ)
    let μ := if h : 0 < (θ:ℝ) then LocallyFiniteRadonMeasure.scale _ θ (ν ⟨(θ:ℝ)⁻¹,inv_pos.mpr h⟩) else νInf
    have hμ : μ.toMeasure {e | e.val=0} = 0 := by
      dsimp only [μ]
      split_ifs with h
      · change (((θ:ℝ≥0∞) • (ν ⟨(θ:ℝ)⁻¹,inv_pos.mpr h⟩).toMeasure) : Measure ActualOperator.LowEnergy)
          {e | e.val=0}=0
        rw [Measure.smul_apply,hZero,smul_zero]
      · exact hZeroInf
    have hAtom := jordan_no_zero_of_lowQuarter_restriction (J θ) (hJsing θ) μ hμ (hEq ▸ hRes)
    exact ⟨hEq,hJsing θ,hAtom.1,hAtom.2,hRes⟩
  · intro θ z hz
    obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ θ.property
    obtain ⟨O,hO,-⟩ := actual_wp_full_heat_orbital_L1 W T MI AC D.slices M D.native gs ns hn θ θ.property hRate z hz
    have h := hJheat θ z hz
    have he : ∃ Y : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R z) atTop (𝓝 Y) := ⟨O,hO⟩
    refine ⟨O,hO,h.1,h.2.1,h.2.2,?_⟩
    rw [wpRegularizedHeatLimit,dite_eq_left he,tendsto_nhds_unique he.choose_spec hO]
  · intro gs ns hn θ hRate
    refine ⟨?_,?_⟩
    · intro F
      rw [hPair θ F]
      exact (actual_wp_signed_compact_canonical_L1 W hGraph E hE T AC MI D.slices M D.native gs ns hn θ θ.property hRate F).2
    · intro K hK hKre q
      exact (actual_wp_regularized_heat_derivative_compact_L1 W hGraph E hE T MI AC D.slices M D.native
        gs ns hn θ θ.property hRate K hK hKre q).2

end WP.V5.Stage1.RegularizedHeat
