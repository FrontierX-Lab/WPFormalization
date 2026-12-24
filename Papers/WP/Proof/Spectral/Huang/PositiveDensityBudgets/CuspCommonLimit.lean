import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.CuspAllTransfer
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LimitComparison
import Papers.WP.Proof.Spectral.Huang.JointCompletion.Canonical

/-! Identification of the universal measure by arbitrary multiplier approximations. -/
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
open WP.V5.Stage1.OrbitalEndpoint WP.V5.AmbientFiniteQ
open WP.V5.Spectral.AmbientCuspCharacterization WP.V5.Spectral.SharpFirstMoment

private def actualCuspValue (F : C_c(ActualOperator.LowEnergy, ℝ)) (g n : ℕ)
    (X : (G₀).Moduli g n (fun _ => 0)) : ℝ :=
  if hs : Stable g n then
    (∫ e, F e ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
      (γ₀ g n hs X)) / (n : ℝ) else 0

set_option maxHeartbeats 4200000 in
-- Compute the entire joint limit before using the real-valued limsup.
private theorem cusp_distance_limit
    (ν : WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hν : CuspCharacterization M₀ ν) (F : C_c(ActualOperator.LowEnergy, ℝ)) (a : ℝ) :
    Tendsto (fun gn : ℕ × ℕ => if hs : Stable gn.1 gn.2 then
      ∫ X : (G₀).Moduli gn.1 gn.2 (fun _ => 0),
        |(∫ e, F e ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ gn.1 gn.2 hs X).group
          (γ₀ gn.1 gn.2 hs X)) / (gn.2 : ℝ) - a| ∂wpProbability G₀ gn.1 gn.2 else 0)
      cuspDominatedWPFilter (𝓝 |a - (∫ e, F e ∂ν.toMeasure)|) := by
  obtain ⟨_,ν',_,_,_,hL1,_,hu,_⟩ := actual_joint_cusp_spectrum_and_low_tail
  have heq : ν = ν' := hu _ hν
  subst ν'
  let : cuspDominatedWPFilter.IsCountablyGenerated := by
    unfold cuspDominatedWPFilter
    infer_instance
  apply tendsto_of_seq_tendsto
  intro s hs
  simp only [cuspDominatedWPFilter, tendsto_inf, tendsto_comap_iff, Function.comp_def] at hs
  let gs (i : ℕ) := (s i).1
  let ns (i : ℕ) := (s i).2
  obtain ⟨hi,he⟩ := (hL1 gs ns hs.1 hs.2).2.2 F
  have hns : ∀ᶠ i in atTop, 3 ≤ ns i := hs.1.eventually_ge_atTop 3
  have hst : ∀ᶠ i in atTop, Stable (gs i) (ns i) := by
    filter_upwards [hns] with i hi'
    unfold Stable
    omega
  have hp : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G₀ (gs i) (ns i)) := by
    filter_upwards [hns,hst] with i hi' hsi
    exact positive_cusps_probability G₀ _ _ hsi (by omega)
  let Z (i : ℕ) := actualCuspValue F (gs i) (ns i)
  have heqZ (i : ℕ) (hsi : Stable (gs i) (ns i)) :
      Z i = fun X : (G₀).Moduli (gs i) (ns i) (fun _ => 0) =>
        (∫ e, F e ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ (gs i) (ns i) hsi X).group
          (γ₀ (gs i) (ns i) hsi X)) / (ns i : ℝ) := by
    funext X
    simp only [Z, actualCuspValue, dite_eq_left hsi]
  have hz : ∀ᶠ i in atTop, Integrable (Z i) (wpProbability G₀ (gs i) (ns i)) := by
    filter_upwards [hi,hst] with i hii hsi
    rw [heqZ i hsi]
    exact hii hsi
  have hlim : Tendsto (fun i => ∫ X, |Z i X - (∫ e, F e ∂ν.toMeasure)|
      ∂wpProbability G₀ (gs i) (ns i)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he ε hε,hst] with i hei hsi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
    rw [heqZ i hsi]
    exact hei hsi
  refine (integral_error_tendsto_distance _ Z hp hz _ a hlim).congr' ?_
  filter_upwards [hst] with i hsi
  dsimp only [gs,ns] at hsi
  simp only [Function.comp_def, Z, actualCuspValue, gs, ns, dite_eq_left hsi]

set_option maxHeartbeats 4400000 in
-- The same measure represents all bump parameters and all rapidly converging polynomials.
/-- The final spectral characterization in Theorem 19.3 holds simultaneously
for every admissible multiplier and every approximating sequence. -/
theorem actual_cusp_all_approximations :
    ∃! ν : WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      CuspCharacterization M₀ ν ∧
      ∀ (b : HuangBump) (L : ℝ), 0 < L →
        tsupport (huangBumpConvolution b) ⊆ Icc (-L) L →
        ∀ (ψ : MultiplierTest) (p : ℕ → Polynomial ℝ) (δ : ℕ → ℝ),
        (∀ᶠ Q in atTop, (Polynomial.X * p Q).natDegree ≤ Q ∧
          ∀ x ∈ Icc 0 (huangMultiplierA b), |(p Q).eval x - testQuotient ψ x| ≤ δ Q) →
        (∃ K : ℝ, ∀ᶠ Q : ℕ in atTop, δ Q ≤ K / (Q : ℝ) ^ 4) →
        Tendsto (fun Q => criticalOrbitalFunctional M₀
          (huangPolynomialTest b (Polynomial.X * p Q)) ((Q : ℝ) * L))
          atTop (𝓝 (∫ e, ψ (energyToAboveOne b e) ∂ν.toMeasure)) := by
  obtain ⟨_,ν,_,_,_,_,hν,hu,_⟩ := actual_joint_cusp_spectrum_and_low_tail
  refine ⟨ν, ⟨hν,?_⟩, fun ν' h' => hu ν' h'.1⟩
  intro b L hL hsupp ψ p δ happ hrapid
  obtain ⟨C,_,h⟩ := actual_cusp_transfer_arbitrary b L hL hsupp ψ
  have hδ : ∀ᶠ Q in atTop, 0 ≤ δ Q := by
    have ha := bump_multiplier_gt_one b
    filter_upwards [happ] with Q hQ
    exact (abs_nonneg _).trans (hQ.2 0 ⟨le_rfl, by linarith⟩)
  have hex : Tendsto (fun Q : ℕ => Real.exp (-(Q : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hub := ((weighted_error_of_rapid_decay δ hδ hrapid).add hex).const_mul C
  simp only [zero_add, mul_zero] at hub
  have hzero : Tendsto (fun i : ℕ => ((0 : ℕ),i)) atTop cuspDominatedWPFilter := by
    simp only [cuspDominatedWPFilter, tendsto_inf, tendsto_comap_iff, Function.comp_def,
      Nat.cast_zero, zero_div]
    exact ⟨tendsto_id,tendsto_const_nhds⟩
  let : cuspDominatedWPFilter.NeBot := hzero.neBot
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub)
  filter_upwards [happ,hδ,eventually_ge_atTop 1] with Q hQ h0 h1
  have hb := h Q h1 (p Q) (δ Q) h0 hQ.1 hQ.2
  rw [(cusp_distance_limit ν hν (cuspMultiplierEnergyTest b ψ)
    (criticalOrbitalFunctional M₀ (huangPolynomialTest b (Polynomial.X * p Q))
      ((Q : ℝ) * L))).limsup_eq] at hb
  rw [Real.norm_eq_abs]
  exact hb

end WP.V5.GenuineChildCut
