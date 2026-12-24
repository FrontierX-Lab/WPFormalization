import Papers.WP.Proof.Spectral.Huang.CuspSpectralParameterEndpoint.Rescale
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Physical
import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Common
import Papers.WP.Proof.Spectral.Huang.PhysicalLimitFamily.Continuity

/-! An actual surface diagonal proves the parameter endpoint. Each fixed
positive-density limit is used first, with an independently chosen integer
surface for that index. No uniform approximation in lambda is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u v w
namespace WP.V5.Spectral.CuspEndpoint
open WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit PhysicalEnergy PhysicalFamily CuspDominated
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (S : SpectralGeometry H)

/-- At each fixed positive lambda the literal SAME source statistic can be
normalized by n, yielding the original nu_lambda integral divided by lambda. -/
lemma fixed_density_cusp_rescale
    (nu : PositiveDensity → Measure ActualOperator.LowEnergy)
    (hnu : PhysicalFamilyProperty S nu) (lam : PositiveDensity)
    (F : C_c(ActualOperator.LowEnergy, ℝ)) :
    (∀ᶠ i in atTop, Integrable
      (fun X : G.Moduli (referenceGenus i) (referenceCusps lam i) (fun _ => 0) =>
        sourceEnergyStatistic S X F / (referenceCusps lam i : ℝ))
      (wpProbability G (referenceGenus i) (referenceCusps lam i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (referenceGenus i) (referenceCusps lam i) (fun _ => 0),
      |sourceEnergyStatistic S X F / (referenceCusps lam i : ℝ) -
        (∫ e, F e ∂nu lam) / lam.val|
      ∂wpProbability G (referenceGenus i) (referenceCusps lam i)) atTop (𝓝 0) := by
  have h := (hnu lam referenceGenus (referenceCusps lam) referenceGenus_tendsto
    (reference_density_tendsto lam)).2.2 F
  have hp := eventual_actual_wp_probability G referenceGenus (referenceCusps lam)
    referenceGenus_tendsto lam.val lam.property (reference_density_tendsto lam)
  have hr : Tendsto (fun i => (referenceGenus i : ℝ) / (referenceCusps lam i : ℝ))
      atTop (𝓝 (lam.val)⁻¹) := by
    simpa only [inv_div] using (reference_density_tendsto lam).inv₀ (ne_of_gt lam.property)
  have he (i : ℕ) (X : G.Moduli (referenceGenus i) (referenceCusps lam i) (fun _ => 0)) :
      (referenceGenus i : ℝ) / (referenceCusps lam i : ℝ) *
        (sourceEnergyStatistic S X F / (referenceGenus i : ℝ)) =
      sourceEnergyStatistic S X F / (referenceCusps lam i : ℝ) := by
    apply div_mul_div_cancel₀'
    dsimp [referenceGenus]
    positivity
  have hh := L1_mul_tendsto (fun i => wpProbability G (referenceGenus i) (referenceCusps lam i))
    (fun i X => sourceEnergyStatistic S X F / (referenceGenus i : ℝ)) hp h.1
    (∫ e, F e ∂nu lam) h.2
    (fun i => (referenceGenus i : ℝ) / (referenceCusps lam i : ℝ)) (lam.val)⁻¹ hr
  have hc : (lam.val)⁻¹ * (∫ e, F e ∂nu lam) = (∫ e, F e ∂nu lam) / lam.val := by
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  simpa only [he, hc] using hh

/-- The hypotheses are proved output properties of the SAME actual source
spectrum. This is an internal reduction; the final source consumer supplies
both real producers and introduces no mean or limit-family field. -/
theorem family_cusp_endpoint_by_diagonal
    (nu : PositiveDensity → Measure ActualOperator.LowEnergy)
    (hnu : PhysicalFamilyProperty S nu) (nuInf : Measure ActualOperator.LowEnergy)
    (hInf : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      CuspPhysicalLimitAt S gs ns nuInf)
    (ls : ℕ → PositiveDensity) (hl : Tendsto (fun j => (ls j).val) atTop atTop)
    (F : C_c(ActualOperator.LowEnergy, ℝ)) :
    Tendsto (fun j => (∫ e, F e ∂nu (ls j)) / (ls j).val)
      atTop (𝓝 (∫ e, F e ∂nuInf)) := by
  classical
  let L : PositiveDensity → ℝ := fun lam => (∫ e, F e ∂nu lam) / lam.val
  have hex : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧
      (ls j).val / 2 ≤ (referenceCusps (ls j) k : ℝ) / (referenceGenus k : ℝ) ∧
      Integrable (fun X : G.Moduli (referenceGenus k) (referenceCusps (ls j) k) (fun _ => 0) =>
        sourceEnergyStatistic S X F / (referenceCusps (ls j) k : ℝ))
        (wpProbability G (referenceGenus k) (referenceCusps (ls j) k)) ∧
      (∫ X : G.Moduli (referenceGenus k) (referenceCusps (ls j) k) (fun _ => 0),
        |sourceEnergyStatistic S X F / (referenceCusps (ls j) k : ℝ) - L (ls j)|
        ∂wpProbability G (referenceGenus k) (referenceCusps (ls j) k)) <
          1 / ((j+1 : ℕ) : ℝ) := by
    intro j
    have h := fixed_density_cusp_rescale S nu hnu (ls j) F
    have hsmall := (tendsto_order.1 h.2).2 (1 / ((j+1 : ℕ) : ℝ)) (by positivity)
    have hnear := (tendsto_order.1 (reference_density_tendsto (ls j))).1
      ((ls j).val / 2) (by linarith [(ls j).property])
    obtain ⟨k, hkj, hnk, hik, hsk⟩ :=
      ((eventually_ge_atTop j).and (hnear.and (h.1.and hsmall))).exists
    exact ⟨k, hkj, hnk.le, hik, hsk⟩
  choose k hk hRatio hI hE using hex
  have hkInf : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  let gs : ℕ → ℕ := fun j => referenceGenus (k j)
  let ns : ℕ → ℕ := fun j => referenceCusps (ls j) (k j)
  have hg : Tendsto gs atTop atTop := referenceGenus_tendsto.comp hkInf
  have hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono hRatio
    exact hl.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hprob := eventual_cusp_domain gs ns hg hd
  have hlim := (hInf gs ns hg hd).2.2 F
  have hbound : ∀ᶠ j in atTop, ‖L (ls j) - (∫ e, F e ∂nuInf)‖ ≤
      1 / ((j+1 : ℕ) : ℝ) +
        (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
          |sourceEnergyStatistic S X F / (ns j : ℝ) - (∫ e, F e ∂nuInf)|
          ∂wpProbability G (gs j) (ns j)) := by
    filter_upwards [hprob] with j hp
    let : IsProbabilityMeasure (wpProbability G (gs j) (ns j)) :=
      SharpFirstMoment.positive_cusps_probability G (gs j) (ns j)
        (by unfold WP.Stable; omega) hp.2.1
    have hdist := integral_constant_distance_le (fun i => wpProbability G (gs i) (ns i))
      (fun i X => sourceEnergyStatistic S X F / (ns i : ℝ)) j (hI j)
      (L (ls j)) (∫ e, F e ∂nuInf)
    rw [Real.norm_eq_abs]
    apply hdist.trans
    exact add_le_add (hE j).le le_rfl
  have hz : Tendsto (fun j => L (ls j) - (∫ e, F e ∂nuInf)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' hbound
    simpa only [add_zero, Function.comp_def] using
      ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)).add hlim.2
  have h := hz.add_const (∫ e, F e ∂nuInf)
  simpa only [zero_add, sub_add_cancel, L] using h

end WP.V5.Spectral.CuspEndpoint
