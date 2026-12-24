import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.AllTransfer
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LimitComparison

/-! The characterization is independent of the approximating sequence. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Spectral.AmbientPositive
open WP.V5.Spectral.PositiveDensityLimit WP.V5.Spectral.PositiveDensityRadon
open WP.V5.Spectral.PositiveTransferError WP.V5.Spectral.PositiveBudgets
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.PositiveDensityTransfer
open WP.V5.Spectral.PhysicalEnergy WP.V5.Spectral.PhysicalFamily
open scoped CompactlySupported

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

local notation "S₀" => actualJointSpectralGeometry
local notation "R₀" => actualJointSpectralRealization
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "M₀" => markedBoundaryFamily J₀
local notation "D₀" => markedBoundarySource J₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open WP.V5.Stage1.PositiveFunctional

set_option maxHeartbeats 3200000 in
-- Evaluating the spectral integral on the actual WP samples uses the dependent source lifts.
/-- For a multiplier test, the family limit in physical energy is an L¹ limit on
the reference genus sequence with the prescribed limiting density. -/
private theorem positive_l1_reference
    (ν : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hν : AmbientActualFamilyProperty A₀ B₀ W₀ γ₀ ν)
    (b : HuangBump) (ψ : MultiplierTest) (lam : PositiveDensity) :
    (∀ᶠ i in atTop, Integrable (actualPositiveValue b ψ (referenceGenus i) (referenceCusps lam i))
      (wpProbability G₀ (referenceGenus i) (referenceCusps lam i))) ∧
    Tendsto (fun i => ∫ X, |actualPositiveValue b ψ (referenceGenus i) (referenceCusps lam i) X -
      (∫ e, ψ (energyToAboveOne b e) ∂(ν lam).toMeasure)|
      ∂wpProbability G₀ (referenceGenus i) (referenceCusps lam i)) atTop (𝓝 0) := by
  let F : C_c(ActualOperator.LowEnergy, ℝ) :=
    { toFun := fun e => ψ (energyToAboveOne b e)
      continuous_toFun := ψ.continuous.comp (continuous_subtype_val.comp
        (energyToAboveOne_isClosedEmbedding b).continuous)
      hasCompactSupport' := (smoothRestriction ψ).hasCompactSupport.comp_isClosedEmbedding
        (energyToAboveOne_isClosedEmbedding b) }
  obtain ⟨hi,he⟩ := hν lam referenceGenus (referenceCusps lam) referenceGenus_tendsto
    (reference_density_tendsto lam) F
  have hs (i : ℕ) : Stable (referenceGenus i) (referenceCusps lam i) := by
    unfold referenceGenus Stable
    omega
  constructor
  · filter_upwards [hi] with i hi'
    exact hi' (hs i)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he ε hε] with i he'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    exact he' (hs i)

set_option maxHeartbeats 3600000 in
-- The simultaneous characterization identifies the canonical orbital and physical WP limits.
/-- Equation V.8 on the same unique family for every supported multiplier and
every polynomial approximation. Only the eventual order-four error estimate
from rapid decay is needed. The test can be nonzero at the top multiplier value. -/
theorem actual_positive_density_all_approximations :
    ∃! ν : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      Continuous ν ∧ AmbientActualFamilyProperty A₀ B₀ W₀ γ₀ ν ∧ AmbientCharacterization M₀ ν ∧
      ∀ (lam : PositiveDensity) (b : HuangBump) (L : ℝ), 0 < L →
        tsupport (huangBumpConvolution b) ⊆ Icc (-L) L →
        ∀ (ψ : MultiplierTest) (p : ℕ → Polynomial ℝ) (δ : ℕ → ℝ),
        (∀ᶠ Q in atTop, (Polynomial.X * p Q).natDegree ≤ Q ∧
          ∀ x ∈ Icc 0 (huangMultiplierA b), |(p Q).eval x - testQuotient ψ x| ≤ δ Q) →
        (∃ K : ℝ, ∀ᶠ Q : ℕ in atTop, δ Q ≤ K / (Q : ℝ) ^ 4) →
        Tendsto (fun Q => orbitalFunctional M₀ lam.val
          (huangPolynomialTest b (Polynomial.X * p Q)) ((Q : ℝ) * L))
          atTop (𝓝 (∫ e, ψ (energyToAboveOne b e) ∂(ν lam).toMeasure)) := by
  obtain ⟨ν,⟨⟨hcont,hν,_⟩,hchar⟩,_⟩ := actual_positive_density_characterization
  refine ⟨ν, ⟨hcont,hν,hchar,?_⟩, fun ν' h' => actual_positive_density_unique ν' ν h'.2.2.1 hchar⟩
  intro lam b L hL hsupp ψ p δ happ hrapid
  obtain ⟨C,c,_,hc,h⟩ := actual_positive_transfer_arbitrary b L hL hsupp ψ {lam.val}
    isCompact_singleton (singleton_subset_iff.mpr lam.property)
  have he := h referenceGenus (referenceCusps lam) referenceGenus_tendsto
    lam.val (mem_singleton _) (reference_density_tendsto lam)
  have hprob := eventual_actual_wp_probability G₀ referenceGenus (referenceCusps lam)
    referenceGenus_tendsto lam.val lam.property (reference_density_tendsto lam)
  obtain ⟨hZ,hL1⟩ := positive_l1_reference ν hν b ψ lam
  have hδ : ∀ᶠ Q in atTop, 0 ≤ δ Q := by
    have ha := bump_multiplier_gt_one b
    filter_upwards [happ] with Q hQ
    exact (abs_nonneg _).trans (hQ.2 0 ⟨le_rfl, by linarith⟩)
  refine common_limit_of_transfer _ _ hprob hZ _ hL1 _ δ
    (weighted_error_of_rapid_decay δ hδ hrapid) C c hc ?_
  filter_upwards [happ, hδ, eventually_ge_atTop 1] with Q hQ h0 h1
  exact (he Q h1 (p Q) (δ Q) h0 hQ.1 hQ.2).2

end WP.V5.GenuineChildCut
