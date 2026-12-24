import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalHeatLargeTime
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalHeatLargeTimeMean
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExpectedVariationTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualPositiveHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.UniformLargeTimeVariation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantWholeIntegral
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantTimeWindow
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalFullSpectralLaw
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The signed regularized spectral law and integrated orbital tails. -/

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

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

theorem joint_actual_wp_orbital_heat_large_time_with_time_integrability :
    ∀ (α : ℝ) (_hα : 0 < α),
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      (∀ t : ℝ, 2 ≤ t →
        Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
          ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/(n:ℝ)) (wpProbability (G₀) g n) ∧
        (∫ X : (G₀).Moduli g n (fun _ => 0),
          ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/(n:ℝ) ∂wpProbability (G₀) g n) ≤ C/Real.sqrt
            t) ∧
      (∀ T : ℝ, 2 ≤ T →
        (∀ᵐ X : (G₀).Moduli g n (fun _ => 0) ∂wpProbability (G₀) g n,
          IntegrableOn (fun t : ℝ => ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/((n:ℝ)*t)) (Ioi
            T)) ∧
        Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
          ∫ t in Ioi T, ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/((n:ℝ)*t))
          (wpProbability (G₀) g n) ∧
        (∫ X : (G₀).Moduli g n (fun _ => 0),
          (∫ t in Ioi T, ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/((n:ℝ)*t))
          ∂wpProbability (G₀) g n) ≤ C/Real.sqrt T) :=
  actual_wp_orbital_heat_large_time_with_time_integrability T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀
    actualJointSpectralRealization μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

theorem joint_actual_wp_orbital_heat_large_time :
    ∀ (α : ℝ) (_hα : 0 < α),
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      (∀ t : ℝ, 2 ≤ t →
        Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
          ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/(n:ℝ)) (wpProbability (G₀) g n) ∧
        (∫ X : (G₀).Moduli g n (fun _ => 0),
          ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/(n:ℝ) ∂wpProbability (G₀) g n) ≤ C/Real.sqrt
            t) ∧
      (∀ T : ℝ, 2 ≤ T →
        Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
          ∫ t in Ioi T, ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/((n:ℝ)*t))
          (wpProbability (G₀) g n) ∧
        (∫ X : (G₀).Moduli g n (fun _ => 0),
          (∫ t in Ioi T, ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/((n:ℝ)*t))
          ∂wpProbability (G₀) g n) ≤ C/Real.sqrt T) :=
  actual_wp_orbital_heat_large_time T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀ actualJointSpectralRealization
    μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

theorem joint_actual_wp_orbital_heat_sub_one_mean :
    ∀ (α : ℝ) (_hα : 0 < α),
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      ∀ t : ℝ, 2 ≤ t →
        Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
          ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/(n:ℝ)) (wpProbability (G₀) g n) ∧
        (∫ X : (G₀).Moduli g n (fun _ => 0),
          ‖actualWpFullHeatOrbital (W₀) X (t:ℂ)-1‖/(n:ℝ) ∂wpProbability (G₀) g n) ≤ C/Real.sqrt
            t :=
  actual_wp_orbital_heat_sub_one_mean T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀ actualJointSpectralRealization
    μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals WP.V5.Stage1.RegularizedHeat.ResidualVariation
open WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open WP.V5.Stage1.RegularizedHeat.WeightedJordan
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

theorem joint_actual_wp_orbital_heat_sub_one_bound :
    ∀ {g n : ℕ} (hs : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _ => 0)) (t : ℝ) (_ht : 0 < t)
    (d : ℝ≥0) (_hd : (d:ℝ) ≤ 1/8),
    ‖actualWpFullHeatOrbital (W₀) X (t:ℂ) - 1‖ ≤
      (∫ e in {e | e.val ≤ (d:ℝ)}, Real.exp (-t*e.val)
        ∂ActualOperator.lowEnergyMeasure (sourceLift (W₀) g n hs X).group ((Γ₀) g n hs X)) +
      (∫ x in Ici d, Real.exp (-t*(x:ℝ)) ∂actualWpIntrinsicVariation (W₀) (Γ₀) (E₀) (e₀) X) +
      (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))) * ‖hyperbolicPlaneHeatDensity (t:ℂ)‖ :=
  actual_wp_orbital_heat_sub_one_bound W₀ Γ₀ E₀ e₀

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.AmbientSpectral WP.Task2.CoefficientsWindows
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology ENNReal NNReal MatrixGroups UpperHalfPlane

theorem joint_actual_wp_positive_low_heat_bound :
    ∃ v₀ ∈ Ioc (0 : ℝ) (1/8), ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
      ∀ (g n : ℕ) (hs : Stable g n), (g : ℝ) ≤ α*(n : ℝ) → n₀ ≤ n →
        ∀ t : ℝ, 0 < t →
          Measurable (fun X : (G₀).Moduli g n (fun _ => 0) =>
            ∫⁻ e in {e | e.val ≤ v₀}, ENNReal.ofReal (Real.exp (-t*e.val))
              ∂ActualOperator.lowEnergyMeasure (sourceLift (W₀) g n hs X).group ((Γ₀) g n hs X)) ∧
          (∫⁻ X : (G₀).Moduli g n (fun _ => 0),
            ∫⁻ e in {e | e.val ≤ v₀}, ENNReal.ofReal (Real.exp (-t*e.val))
              ∂ActualOperator.lowEnergyMeasure (sourceLift (W₀) g n hs X).group ((Γ₀) g n hs X)
            ∂wpProbability (G₀) g n) ≤ ENNReal.ofReal (C*(n : ℝ)/Real.sqrt t) :=
  actual_wp_positive_low_heat_bound T₀ A₀ AC₀ B₀ W₀ Γ₀ X₀ actualJointSpectralRealization μ₀
    (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

theorem joint_actual_wp_uniform_expected_high_energy_exponential :
    ∀ (α : ℝ),
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      ∀ (B : ℝ≥0) (t : ℝ), 1 ≤ t →
        Integrable (fun X : (G₀).Moduli g n (fun _ => 0) =>
          actualWpVariationHeatTail (W₀) (Γ₀) (E₀) (e₀) X t B) (wpProbability (G₀) g n) ∧
        (∫ X : (G₀).Moduli g n (fun _ => 0),
          actualWpVariationHeatTail (W₀) (Γ₀) (E₀) (e₀) X t B ∂wpProbability (G₀) g n) ≤
          C * Real.exp (-(t-1)*(B:ℝ)) :=
  actual_wp_uniform_expected_high_energy_exponential W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices
    (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology

theorem joint_actual_wp_whole_orbital_integral_L1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ)
    (_hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)),
    (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _=>0) =>
      actualWpOrbitalHeatIntegral (W₀) X/(ns i:ℝ)) (wpProbability (G₀) (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _=>0),
      |actualWpOrbitalHeatIntegral (W₀) X/(ns i:ℝ)-wpOrbitalHeatLimitIntegral (U₀).bordered θ|
      ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) :=
  actual_wp_whole_orbital_integral_L1 T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀ actualJointSpectralRealization
    μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology

theorem joint_actual_wp_orbital_heat_compact_integral_L1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0 ≤ θ)
    (_hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ))
    (ε τ : ℝ) (_hε : 0 < ε) (_hτ : ε ≤ τ),
    let D (i : ℕ) (X : (G₀).Moduli (gs i) (ns i) (fun _=>0)) :=
      ∫ t in Icc ε τ, |(actualWpFullHeatOrbital (W₀) X (t:ℂ)).re / (ns i:ℝ) -
        wpOrbitalHeatLimit (U₀).bordered θ t| / t
    (∀ᶠ i in atTop, Integrable (D i) (wpProbability (G₀) (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X, D i X ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) :=
  actual_wp_orbital_heat_compact_integral_L1 W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (D₀).slices (U₀).bordered
    (D₀).native

end WP.V5.Stage1.RegularizedHeat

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

theorem joint_canonical_full_regularized_spectral_law :
    ∃ (m : ℝ≥0 → LocallyFiniteSignedRadonMeasure ℝ≥0)
      (J : ℝ≥0 → RadonDifferencePair ℝ≥0)
      (ν : PositiveDensity → LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
      (νInf : LocallyFiniteRadonMeasure ActualOperator.LowEnergy),
      Continuous[NNReal.instTopologicalSpace,
        (inferInstance : UniformSpace (LocallyFiniteSignedRadonMeasure ℝ≥0)).toTopologicalSpace]
          m ∧
      AmbientCharacterization (U₀).bordered ν ∧ AmbientCuspCharacterization.CuspCharacterization
        (U₀).bordered νInf ∧
      (∀ θ, LocallyFiniteSignedRadonMeasure.ofDifference _ (J θ) = m θ ∧
        (J θ).1.toMeasure ⟂ₘ (J θ).2.toMeasure ∧
        (J θ).1.toMeasure {0} = 0 ∧ (J θ).2.toMeasure {0} = 0 ∧
        restrictSignedLowQuarter (m θ) = lowEnergyPositiveAsSigned
          (if h : 0 < (θ:ℝ) then LocallyFiniteRadonMeasure.scale _ θ (ν ⟨(θ:ℝ)⁻¹,inv_pos.mpr h⟩)
            else νInf)) ∧
      (∀ (θ : ℝ≥0) (z : ℂ), 0<z.re →
        ∃ O : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue (U₀).bordered θ R z) atTop (𝓝 O) ∧
          Integrable (fun x : ℝ≥0 => heatTest z x) (J θ).1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => heatTest z x) (J θ).2.toMeasure ∧
          ((∫ x : ℝ≥0, heatTest z x ∂(J θ).1.toMeasure)-
            (∫ x : ℝ≥0, heatTest z x ∂(J θ).2.toMeasure)) = wpRegularizedHeatLimit (U₀).bordered
              θ z ∧
          wpRegularizedHeatLimit (U₀).bordered θ z =
            (((2*Real.pi*(1+2*(θ:ℝ))):ℝ):ℂ)*hyperbolicPlaneHeatDensity z + O) ∧
      ∀ (gs ns : ℕ → ℕ), Tendsto ns atTop atTop → ∀ θ : ℝ≥0,
        Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 (θ:ℝ)) →
        (∀ F : C_c(ℝ≥0,ℝ),
          Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
            |canonicalWpCompactSigned (W₀) (Γ₀) (E₀) X F/(ns i:ℝ) -
              LocallyFiniteSignedRadonMeasure.pairing _ (m θ) F| ∂wpProbability (G₀) (gs i) (ns
                i)) atTop (𝓝 0)) ∧
        (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 0<z.re) → ∀ q : ℕ,
          Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
            sSup ((fun z => ‖iteratedDeriv q (fun w => canonicalWpRegularizedHeat (W₀) (Γ₀) (E₀)
              X w/(ns i:ℂ)) z -
              iteratedDeriv q (wpRegularizedHeatLimit (U₀).bordered θ) z‖) '' K) ∂wpProbability
                (G₀) (gs i) (ns i)) atTop (𝓝 0)) :=
  canonical_full_regularized_spectral_law W₀ Γ₀ E₀ e₀ T₀ μ₀ AC₀ (U₀).bordered D₀ X₀
    actualJointSpectralRealization normalizedHuangBump

end WP.V5.Stage1.RegularizedHeat
