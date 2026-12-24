import Papers.WP.Proof.Spectral.Huang.CuspSpectralParameterEndpoint.Vague
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Actual
import Papers.WP.Proof.Spectral.Huang.ActualPhysicalFamily.Whole

/-! Both measure families are constructed from the SAME original normal
source. Their physical catalogues are identified by the existing full
closed-operator multiplicity dictionary before applying the diagonal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u v w z
namespace WP.V5.Spectral.CuspEndpoint
open WP WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.BorderedSource WP.V5.Task2.CriticalMoving
open CriticalCountProof CriticalMeanProof PositiveDensityLimit PhysicalEnergy PhysicalFamily
open CuspDominated MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
  (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
  (hGraph : Wrappers.SourceGraphCertificates W)
include B W D Top MI AC RH

/-- No mean, covariance, limit-family or endpoint assumption: the existing
actual finite-density family and the proved cusp-limit are supplied on the
same A.bordered/D.native and same original S/RH/W/closed-operator graph. -/
theorem actual_physical_cusp_parameter_endpoint (b : HuangBump) :
    ∃ nu : PositiveDensity → Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
    ∃ nuInf : Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      Continuous nu ∧ ActualFamilyProperty A B W hGraph nu ∧
      (∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
        Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
        CuspPhysicalLimitAt S gs ns nuInf.toMeasure) ∧
      Tendsto (fun lam : PositiveDensity =>
        Probability.LocallyFiniteRadonMeasure.scale ActualOperator.LowEnergy
          (NNReal.mk ((lam.val)⁻¹) (inv_nonneg.mpr lam.property.le)) (nu lam)) atTop (𝓝 nuInf) := by
  obtain ⟨nu, hnu, _hu⟩ :=
    ActualPhysicalFamily.actual_physical_family_vague_continuous_uniform_complete
    A B W D Top MI AC S RH hGraph b
  have hSource := actualFamily_to_sourceFamily A S RH B W hGraph nu hnu.2.1
  obtain ⟨muInf, hActualInf, _hInfUnique⟩ :=
    actual_cusp_full_multiplicity_common_measure A B W D Top MI AC S RH hGraph b
  have hInf : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      CuspPhysicalLimitAt S gs ns muInf := by
    intro gs ns hg hd
    have h := hActualInf gs ns hg hd
    have hstable : ∀ᶠ i in atTop, WP.Stable (gs i) (ns i) := by
      filter_upwards [hg.eventually_ge_atTop 2] with i hi
      unfold WP.Stable
      omega
    refine ⟨h.1, h.2.1, ?_⟩
    intro F
    obtain ⟨hI, hL⟩ := h.2.2 F
    constructor
    · filter_upwards [hstable, hI] with i hs hi
      simpa only [FullMultiplicity.actual_integral_eq_original_energy_statistic
        S A RH B W hGraph] using hi hs
    · apply tendsto_order.2
      constructor
      · intro c hc
        filter_upwards with i
        exact hc.trans_le (integral_nonneg (fun _ => abs_nonneg _))
      · intro eps heps
        filter_upwards [hstable, hL eps heps] with i hs hi
        simpa only [FullMultiplicity.actual_integral_eq_original_energy_statistic
          S A RH B W hGraph] using hi hs
  let nRef : ℕ → ℕ := fun i => (referenceGenus i)^2
  have hdRef : Tendsto (fun i => (nRef i : ℝ) / (referenceGenus i : ℝ)) atTop atTop := by
    have he : (fun i => (nRef i : ℝ) / (referenceGenus i : ℝ)) =
        fun i => (referenceGenus i : ℝ) := by
      funext i
      have hp : (referenceGenus i : ℝ) ≠ 0 := by dsimp [referenceGenus]; positivity
      dsimp only [nRef]
      push_cast
      rw [pow_two, mul_div_cancel_right₀ _ hp]
    rw [he]
    exact tendsto_natCast_atTop_atTop.comp referenceGenus_tendsto
  have hInfRef := hInf referenceGenus nRef referenceGenus_tendsto hdRef
  let nuInf : Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy :=
    ⟨muInf, hInfRef.2.1, hInfRef.1⟩
  refine ⟨nu, nuInf, hnu.1, hnu.2.1, hInf, ?_⟩
  exact cusp_vague_endpoint S nu hSource nuInf hInf

end WP.V5.Spectral.CuspEndpoint
