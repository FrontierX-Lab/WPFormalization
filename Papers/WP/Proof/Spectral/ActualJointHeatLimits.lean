import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalSourceL1Laws
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.LimitHeatAnalytic
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SignedRadonHeatLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantLimitIntegral
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbitalPositivity
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantPantsMean
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Signed limits, analytic convergence and determinant positivity on one source. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open WP.V5.Spectral WP.V5.Task2.CriticalMoving.Wrappers
local notation "U₀" => markedBoundaryCarrier AC₀ J₀ μ₀
local notation "Y₀" => actual_joint_spectral_regularity
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "X₀" => actualJointSpectralGeometry
local notation "Λ₀" =>
  WP.V5.AmbientSpectral.AmbientSpectralRealization.toLegacy (A := U₀)
    actualJointSpectralRealization

local notation "Γ₀" => closed_source_graph_certificates W₀
local notation "D₀" => markedBoundarySource J₀
local notation "E₀" => WP.V5.Stage1.RegularizedHeat.joint_intrinsic_variation_tail.choose
local notation "e₀" =>
  WP.V5.Stage1.RegularizedHeat.joint_intrinsic_variation_tail.choose_spec.choose

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral
open WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedGeometric
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

theorem joint_canonical_wp_exists_unique_signed_radon_limit :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)),
    ∃! σ : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0,
      ∀ F : C_c(ℝ≥0,ℝ), WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F =
        wpCompactSignedLimit (U₀).bordered θ F ∧
      Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
        |canonicalWpCompactSigned (W₀) (Γ₀) (E₀) X F/(ns i:ℝ) -
          WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 σ F| ∂wpProbability (G₀)
            (gs i) (ns i)) atTop (𝓝 0) :=
  canonical_wp_exists_unique_signed_radon_limit W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

theorem joint_actual_wp_signed_limit_representative :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (_ht : 0<t),
    ∃ (ν : Bool → FiniteMeasure ℝ≥0),
      ∀ F : C_c(ℝ≥0,ℝ), WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
        (WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0
          ⟨unweight_finite_radon (ν true) t,unweight_finite_radon (ν false) t⟩) F =
        wpCompactSignedLimit (U₀).bordered θ F :=
  actual_wp_signed_limit_representative W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral
open WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedGeometric
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

theorem joint_canonical_wp_compact_signed_expectation_tendsto :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (F : C_c(ℝ≥0,ℝ)),
    Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
      canonicalWpCompactSigned (W₀) (Γ₀) (E₀) X F/(ns i:ℝ) ∂wpProbability (G₀) (gs i) (ns i))
      atTop (𝓝 (wpCompactSignedLimit (U₀).bordered θ F)) :=
  canonical_wp_compact_signed_expectation_tendsto W₀ Γ₀ E₀ e₀ T₀ AC₀ μ₀ (D₀).slices
    (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral
open WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedGeometric
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

theorem joint_canonical_wp_regularized_heat_derivative_compact_L1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (K : Set ℂ) (_hK : IsCompact K) (_hKre : ∀ z ∈ K, 0 < z.re) (q : ℕ),
    (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _ => 0) =>
      sSup ((fun z => ‖iteratedDeriv q (fun w => canonicalWpRegularizedHeat (W₀) (Γ₀) (E₀) X
        w/(ns i:ℂ)) z -
        iteratedDeriv q (wpRegularizedHeatLimit (U₀).bordered θ) z‖) '' K)) (wpProbability (G₀)
          (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
      sSup ((fun z => ‖iteratedDeriv q (fun w => canonicalWpRegularizedHeat (W₀) (Γ₀) (E₀) X
        w/(ns i:ℂ)) z -
        iteratedDeriv q (wpRegularizedHeatLimit (U₀).bordered θ) z‖) '' K) ∂wpProbability (G₀)
          (gs i) (ns i))
      atTop (𝓝 0) :=
  canonical_wp_regularized_heat_derivative_compact_L1 W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices
    (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

theorem joint_wp_regularized_heat_limit_analyticOnNhd :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)),
    AnalyticOnNhd ℂ (wpRegularizedHeatLimit (U₀).bordered θ) {z : ℂ | 0 < z.re} :=
  wp_regularized_heat_limit_analyticOnNhd W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedHeat.ResidualVariation
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

theorem joint_actual_wp_signed_radon_limit_heat_transform :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)),
    ∃ J : WP.Probability.RadonDifferencePair ℝ≥0,
      J.1.toMeasure ⟂ₘ J.2.toMeasure ∧
      (∀ F : C_c(ℝ≥0,ℝ), WP.Probability.radonDifferencePairing ℝ≥0 J F = wpCompactSignedLimit
        (U₀).bordered θ F) ∧
      (∀ z : ℂ, 0<z.re →
        Integrable (fun x : ℝ≥0 => heatTest z x) J.1.toMeasure ∧
        Integrable (fun x : ℝ≥0 => heatTest z x) J.2.toMeasure ∧
        ((∫ x : ℝ≥0, heatTest z x ∂J.1.toMeasure)-(∫ x : ℝ≥0, heatTest z x ∂J.2.toMeasure)) =
          wpRegularizedHeatLimit (U₀).bordered θ z) :=
  actual_wp_signed_radon_limit_heat_transform W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral
open WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedGeometric
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

theorem joint_canonical_wp_regularized_spectral_heat_L1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (z : ℂ) (_hz : 0 < z.re),
    ∃ limit : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue (U₀).bordered θ R z) atTop (𝓝 limit) ∧
      (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _ => 0) =>
        canonicalWpRegularizedHeat (W₀) (Γ₀) (E₀) X z / (ns i : ℂ)) (wpProbability (G₀) (gs i)
          (ns i))) ∧
      Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
        ‖canonicalWpRegularizedHeat (W₀) (Γ₀) (E₀) X z / (ns i : ℂ) -
          (((2*Real.pi*(1+2*θ) : ℝ) : ℂ)*hyperbolicPlaneHeatDensity z + limit)‖
          ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) :=
  canonical_wp_regularized_spectral_heat_L1 W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.PhysicalEnergy WP.V5.AmbientSpectral
open WP.V5.Spectral.CriticalMeanProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedGeometric
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal CompactlySupported MatrixGroups UpperHalfPlane

theorem joint_canonical_wp_regularized_heat_compact_L1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ) (_hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (K : Set ℂ) (_hK : IsCompact K) (_hKre : ∀ z ∈ K, 0 < z.re),
    ContinuousOn (wpRegularizedHeatLimit (U₀).bordered θ) K ∧
      (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _ => 0) =>
        sSup ((fun z => dist (canonicalWpRegularizedHeat (W₀) (Γ₀) (E₀) X z / (ns i : ℂ))
          (wpRegularizedHeatLimit (U₀).bordered θ z)) '' K)) (wpProbability (G₀) (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
        sSup ((fun z => dist (canonicalWpRegularizedHeat (W₀) (Γ₀) (E₀) X z / (ns i : ℂ))
          (wpRegularizedHeatLimit (U₀).bordered θ z)) '' K) ∂wpProbability (G₀) (gs i) (ns i))
            atTop (𝓝 0) :=
  canonical_wp_regularized_heat_compact_L1 W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology

theorem joint_wp_orbital_heat_limit_integral_properties :
    (∀ θ : ℝ, 0 ≤ θ →
      IntegrableOn (fun t => wpOrbitalHeatLimit (U₀).bordered θ t / t) (Ioi 0) ∧
      0 < wpOrbitalHeatLimitIntegral (U₀).bordered θ) ∧
    ContinuousOn (wpOrbitalHeatLimitIntegral (U₀).bordered) (Ici 0) :=
  wp_orbital_heat_limit_integral_properties T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀
    actualJointSpectralRealization μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Stage1.RegularizedGeometric SimpleHeat WP.V5.Spectral.InverseShort
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Critical.DisjointPants
open scoped _root_.Topology ENNReal MatrixGroups UpperHalfPlane

theorem joint_wp_orbital_heat_limit_strictly_positive :
    ∀ (θ t : ℝ) (_hθ : 0≤θ) (_ht : 0<t),
    0 < wpOrbitalHeatLimit (U₀).bordered θ t :=
  wp_orbital_heat_limit_strictly_positive T₀ A₀ AC₀ B₀ W₀ μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Spectral.PositiveDensityLimit
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Stage1.RegularizedGeometric SimpleHeat WP.V5.Spectral.InverseShort
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Critical.DisjointPants
open scoped _root_.Topology ENNReal MatrixGroups UpperHalfPlane

theorem joint_wp_orbital_heat_limit_integral_strictly_positive :
    ∀ (θ : ℝ) (_hθ : 0≤θ) (_hI : IntegrableOn (fun t => wpOrbitalHeatLimit (U₀).bordered θ t/t)
      (Ioi (0:ℝ))),
    0 < wpOrbitalHeatLimitIntegral (U₀).bordered θ :=
  wp_orbital_heat_limit_integral_strictly_positive T₀ A₀ AC₀ B₀ W₀ μ₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open WP.V5.Critical.DisjointPants
open WP.V5.Stage1.HTStatementAudit WP.Analysis
open scoped _root_.Topology ENNReal

theorem joint_determinant_pants_window_positive_mean :
    ∀ {g n : ℕ} (_hg : 3≤g) (_hn : 2≤n)
    (c : ℝ) (_hc : 0<c) (_hV : c≤(n:ℝ)*volumeModel jointTheory g (n-1)/volumeModel jointTheory g
      n),
    ENNReal.ofReal ((c*(3/512))*(n:ℝ)) ≤
      ∫⁻ X : (G₀).Moduli g n (fun _=>0), (windowCount (T₀) X (1/4) (fun _ : Fin 1 => Ioc (1/8)
        (1/4)) : ℝ≥0∞)
        ∂wpProbability (G₀) g n :=
  determinant_pants_window_positive_mean T₀ μ₀

end WP.V5.Stage1.RegularizedHeat
