import Papers.WP.Proof.Spectral.FixedEnergy.CanonicalFixedEnergyLimits
import Papers.WP.Proof.Spectral.FixedEnergy.LiteralPantsAndSpectrum
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Fixed-energy positive spectrum and pants counts on the same WP realization. -/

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

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory
open scoped ENNReal CompactlySupported _root_.Topology
open WP WP.External
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelLongWaist
open WP.V5.Stage1.LocalizedLowerCount

theorem joint_canonical_fixed_energy_compact_L1 :
    ∀ (n : ℕ → ℕ)
    (_hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (_hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (f : C_c(ActualOperator.LowEnergy, ℝ)),
    let d (g : ℕ) := (n g : ℝ) ^ 2 / g
    let Z (g : ℕ) (X : (G₀).Moduli g (n g) (fun _ => 0)) :=
      actualPositiveEnergyTest (A := U₀) (W₀) (Γ₀) g (n g) X f / d g
    (∀ᶠ g in atTop, Integrable (Z g) (wpProbability (G₀) g (n g))) ∧
      Tendsto (fun g => ∫ X, |Z g X - ∫ e, f e ∂fixedEnergyModelMeasure|
        ∂wpProbability (G₀) g (n g)) atTop (𝓝 0) ∧
      Tendsto (fun g => ∫ X, Z g X ∂wpProbability (G₀) g (n g))
        atTop (𝓝 (∫ e, f e ∂fixedEnergyModelMeasure)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun g => wpProbability (G₀) g (n g)
        {X | ε < |Z g X - ∫ e, f e ∂fixedEnergyModelMeasure|}) atTop (𝓝 0)) :=
  canonical_fixed_energy_compact_L1 (A := U₀) W₀ D₀ T₀ AC₀ K₀ μ₀ R₀ X₀ Λ₀

end WP.V5.Stage1.FixedEnergy

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory
open scoped UpperHalfPlane ENNReal CompactlySupported _root_.Topology
open WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.PantsEnergy
open WP.Geometry.HyperbolicCusps WP.V5.Local
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers

theorem joint_literal_fixed_energy_pants_spectrum_L1 :
    ∀ (n : ℕ → ℕ)
    (_hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (_hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (t : ActualOperator.LowEnergy),
    Tendsto (fun g => ∫ X : (G₀).Moduli g (n g) (fun _ => 0),
      |actualPositiveEnergyPrefixCount (A := U₀) (W₀) (Γ₀) X t /
        ((n g : ℝ) ^ 2 / g) - (pantsEnergyCount (H₀) X t.val : ℝ) / ((n g : ℝ) ^ 2 / g)|
        ∂wpProbability (G₀) g (n g)) atTop (𝓝 0) :=
  fun n hSub hFast => literal_fixed_energy_pants_spectrum_L1 (A := U₀) W₀ T₀ AC₀ D₀ K₀ μ₀ n hSub
    hFast R₀ X₀ Λ₀

end WP.V5.Stage1.FixedEnergy

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory
open scoped ENNReal CompactlySupported _root_.Topology
open WP WP.External
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelLongWaist
open WP.V5.Stage1.LocalizedLowerCount

theorem joint_canonical_fixed_energy_expected_spectrum :
    ∀ (g m : ℕ → ℕ)
    (_hg : Tendsto g atTop atTop)
    (_hSuper : Tendsto (fun i => (m i : ℝ) / Real.sqrt (g i : ℝ)) atTop atTop)
    (_hDensity : Tendsto (fun i => (m i : ℝ) / (g i : ℝ)) atTop (𝓝 0))
    (f : C_c(ActualOperator.LowEnergy, ℝ)),
    (∀ᶠ i in atTop, Integrable
      (fun X => actualPositiveEnergyTest (A := U₀) (W₀) (Γ₀)
        (g i) (m i) X f / ((m i : ℝ) ^ 2 / g i))
      (wpProbability (G₀) (g i) (m i))) ∧
    Tendsto (fun i => ∫ X, actualPositiveEnergyTest (A := U₀) (W₀) (Γ₀)
      (g i) (m i) X f / ((m i : ℝ) ^ 2 / g i) ∂wpProbability (G₀) (g i) (m i))
      atTop (𝓝 (∫ e, f e ∂fixedEnergyModelMeasure)) :=
  canonical_fixed_energy_expected_spectrum (A := U₀) W₀ D₀ X₀ Λ₀

end WP.V5.Stage1.FixedEnergy

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory
open scoped ENNReal CompactlySupported _root_.Topology
open WP WP.External
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelLongWaist
open WP.V5.Stage1.LocalizedLowerCount

theorem joint_canonical_fixed_energy_pants_L2 :
    ∀ (n : ℕ → ℕ)
    (_hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (_hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (t : ActualOperator.LowEnergy),
    (∀ᶠ g in atTop, MemLp (fun X : (G₀).Moduli g (n g) (fun _ => 0) =>
      (pantsEnergyCount (H₀) X t.val : ℝ) / ((n g : ℝ) ^ 2 / g)) 2 (wpProbability (G₀) g (n g))) ∧
    Tendsto (fun g => ∫ X : (G₀).Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount (H₀) X t.val : ℝ) / ((n g : ℝ) ^ 2 / g) -
        (fixedEnergyModelMeasure (Iic t)).toReal) ^ 2 ∂wpProbability (G₀) g (n g))
      atTop (𝓝 0) :=
  canonical_fixed_energy_pants_L2 (A := U₀) W₀ D₀ T₀ AC₀ K₀ μ₀

end WP.V5.Stage1.FixedEnergy
