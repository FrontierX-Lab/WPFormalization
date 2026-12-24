import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.CharacterizationUnique
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTransferError.Actual
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.TraceSupportLength

/-! Positive-density applications on the same physical WP law. -/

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

set_option maxHeartbeats 2500000 in
-- Keep the same physical spectral measure, including tests nonzero at zero.
/-- The positive-density compact-uniform L¹ limit for the canonical WP family. -/
theorem actual_positive_density_L1 :
    ∃! ν : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      Continuous ν ∧ AmbientActualFamilyProperty A₀ B₀ W₀ γ₀ ν ∧
      ∀ (F : C_c(ActualOperator.LowEnergy, ℝ)) (K : Set PositiveDensity), IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧ ∀ g : ℕ, N ≤ g → ∀ n : ℕ, ∀ hs : Stable g n,
          ∀ lam ∈ K, (n : ℝ) / (g : ℝ) = lam.val →
            (∫ X : (G₀).Moduli g n (fun _ => 0),
              |(∫ e, F e ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
                (γ₀ g n hs X)) / (g : ℝ) - (∫ e, F e ∂(ν lam).toMeasure)|
              ∂wpProbability G₀ g n) < ε :=
  actual_positive_density_continuous_CcL1 A₀ B₀ W₀ S₀ R₀ γ₀ M₀ D₀ T₀ μ₀ AC₀ normalizedHuangBump

set_option maxHeartbeats 2500000 in
-- The family and the orbital functional use the same application of the marked source.
/-- The same limit has the fixed-multiplier orbital characterization. -/
theorem actual_positive_density_characterization :
    ∃! ν : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy,
      (Continuous ν ∧ AmbientActualFamilyProperty A₀ B₀ W₀ γ₀ ν ∧
      ∀ (F : C_c(ActualOperator.LowEnergy, ℝ)) (K : Set PositiveDensity), IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧ ∀ g : ℕ, N ≤ g → ∀ n : ℕ, ∀ hs : Stable g n,
          ∀ lam ∈ K, (n : ℝ) / (g : ℝ) = lam.val →
            (∫ X : (G₀).Moduli g n (fun _ => 0),
              |(∫ e, F e ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ g n hs X).group
                (γ₀ g n hs X)) / (g : ℝ) - (∫ e, F e ∂(ν lam).toMeasure)|
              ∂wpProbability G₀ g n) < ε) ∧ AmbientCharacterization M₀ ν :=
  actual_positive_density_with_characterization A₀ B₀ W₀ S₀ R₀ γ₀ M₀ D₀ T₀ μ₀ AC₀
    normalizedHuangBump

/-- The orbital identity alone determines the family. -/
theorem actual_positive_density_unique
    (ν ν' : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (h : AmbientCharacterization M₀ ν) (h' : AmbientCharacterization M₀ ν') : ν = ν' :=
  ambient_characterization_determines_family M₀ normalizedHuangBump ν ν' h h'

set_option maxHeartbeats 3300000 in
-- All spectral and orbital terms refer to the same genus, lengths and labelled surfaces.
/-- Transfer for each fixed polynomial degree, with the genus limit taken first. -/
theorem actual_positive_transfer
    (b : HuangBump) (L : ℝ) (hL : 1 ≤ L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L)
    (ψ : MultiplierTest) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      ∀ lam : ℝ, lam ∈ K → Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam) →
      ∀ hs : ∀ i, Stable (gs i) (ns i), ∀ Q : ℕ, 1 ≤ Q →
      (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _ => 0) =>
        (∫ e : ActualOperator.LowEnergy, ψ (energyToAboveOne b e)
          ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ (gs i) (ns i) (hs i) X).group
            (γ₀ (gs i) (ns i) (hs i) X)) / (gs i : ℝ)) (wpProbability G₀ (gs i) (ns i))) ∧
      Filter.limsup (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
        |(∫ e : ActualOperator.LowEnergy, ψ (energyToAboveOne b e)
          ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ (gs i) (ns i) (hs i) X).group
            (γ₀ (gs i) (ns i) (hs i) X)) / (gs i : ℝ) -
          WP.V5.Stage1.PositiveFunctional.orbitalFunctional M₀ lam
            (huangPolynomialTest b (Polynomial.X * shiftedChebyshevTruncation
              (huangMultiplierA b) (testQuotient ψ) Q)) ((Q : ℝ) * L)|
        ∂wpProbability G₀ (gs i) (ns i)) atTop ≤
      C * ((1 + (Q : ℝ) ^ 2) * SmoothCertificate.error (huangMultiplierA b)
        (testQuotient ψ) 0 Q + Real.exp (-c * (Q : ℝ))) := by
  obtain ⟨B,hB,ht⟩ := convolution_bounds_at_length b L (zero_lt_one.trans_le hL) hsupp
  exact compact_actual_spectral_transfer_error A₀ S₀ R₀ T₀ μ₀ AC₀ B₀ W₀ M₀ D₀ γ₀
    b L B hL hB ht ψ K hK hpos

end WP.V5.GenuineChildCut
