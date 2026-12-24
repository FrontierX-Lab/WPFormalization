import Papers.WP.Proof.Spectral.Huang.ModelDistribution.LiteralContour
import Papers.WP.Proof.Spectral.Huang.Critical.ActualSharpEnvelopeMoment
import Papers.WP.Proof.Spectral.Huang.CriticalKernel.CriticalKernelComplete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Count
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Complete
import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Polynomial
import Papers.WP.Proof.Spectral.FixedEnergy.CompactLowCount
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Continuous
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Complete
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Actual WP mean estimates, kernel control and the physical funnel integral. -/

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

open WP.V5.Spectral
local notation "U₀" => markedBoundaryCarrier AC₀ J₀ μ₀
local notation "Y₀" => actual_joint_spectral_regularity
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "X₀" => actualJointSpectralGeometry
local notation "Λ₀" =>
  WP.V5.AmbientSpectral.AmbientSpectralRealization.toLegacy (A := U₀)
    actualJointSpectralRealization

namespace WP.V5.Spectral.CriticalMeanProof

open WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open SharpFirstMoment DetectorProof Filter MeasureTheory
open scoped _root_.Topology

theorem joint_actual_critical_envelope_sharp_first_moment :
    ∃ (d : HuangPolynomialData (G₀) (H₀) (U₀) normalizedHuangBump) (I J bf : ℝ),
      FirstMomentTarget (G₀) (H₀) (U₀) normalizedHuangBump d I J bf ∧
      ∀ (M : ℝ), 0 < M → ∀ᶠ g : ℕ in atTop, ∀ (n Q : ℕ) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q)
        (_hcritical : (n + 1 : ℝ) ≤ M * Real.sqrt g),
        ∃ hg : 3 ≤ g,
          (Integrable (fun X => actualTrace (U₀) (B₀) (W₀) g n (by unfold WP.Stable; omega)
            X normalizedHuangBump Q 1 d.length) (wpProbability (G₀) g n) ∧
          (∫ X, actualTrace (U₀) (B₀) (W₀) g n (by unfold WP.Stable; omega)
            X normalizedHuangBump Q 1 d.length ∂wpProbability (G₀) g n) ≤
              firstMomentConstant normalizedHuangBump I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
          ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
            Integrable (fun X => actualTrace (U₀) (B₀) (W₀) g n (by unfold WP.Stable; omega)
              X normalizedHuangBump Q p d.length) (wpProbability (G₀) g n) ∧
            Integrable (fun X => huangPrimitiveOrbital (H₀) X
              (huangPolynomialTest normalizedHuangBump (Polynomial.X * p)) ((Q : ℝ) * d.length))
              (wpProbability (G₀) g n) ∧
            (∫ X, |huangPrimitiveOrbital (H₀) X (huangPolynomialTest normalizedHuangBump
              (Polynomial.X * p))
              ((Q : ℝ) * d.length)| ∂wpProbability (G₀) g n) ≤
                huangPolynomialNorm normalizedHuangBump p *
                  (firstMomentConstant normalizedHuangBump I bf * ((g : ℝ) + (n : ℝ) * Q) +
                    (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I +
                    (n : ℝ) * J * (Q : ℝ) ^ 2) :=
  actual_critical_envelope_sharp_first_moment G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    normalizedHuangBump

end WP.V5.Spectral.CriticalMeanProof

namespace WP.V5.Spectral.RetainedProof

open WP WP.External WP.V5.Spectral.RawFollowup Filter Finset Real
open scoped _root_.Topology

theorem joint_critical_kernel_complete :
    ∀ (M : ℝ) (_hM : 0 < M),
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/4 ∧ ∃ C : ℕ, 8 ≤ C ∧ θ*(C : ℝ) < 1/2 ∧
      CriticalKernelTarget (G₀) M θ C :=
  critical_kernel_complete G₀

end WP.V5.Spectral.RetainedProof

namespace WP.V5.Spectral.NormalSourceMean

open WP.External ActualTraceReview Real Filter Polynomial MeasureTheory
open scoped _root_.Topology

theorem joint_critical_actual_expected_count_from_bordered_source :
    ∀ (M ε : ℝ) (_hM : 0 < M) (_hε : 0 < ε) (_hquarter : ε < 1 / 4),
    CriticalExpectedCountBound (G₀) (H₀) (X₀) M ε :=
  critical_actual_expected_count_from_bordered_source G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    X₀ Λ₀ normalizedHuangBump

end WP.V5.Spectral.NormalSourceMean

namespace WP.V5.Spectral.NativeFullAssembly

open WP WP.External WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.NativeQuadraticWaistProof WP.V5.Spectral.OrbitalQuadraticNativeProof
open WP.V5.Spectral.NativeSLPrimitiveProof WP.V5.Spectral.NativeWaistIntegrabilityProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next MeasureTheory Set Real

theorem joint_source_correction_w2_full_model_orbital :
    ∀ (f : HuangTestSpace) (T B : ℝ) (_hf : HuangTest f T B),
    correctionW2 (G₀) (H₀) (U₀) f=
      ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*physicalModelOrbital f T s :=
  source_correction_w2_full_model_orbital G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
      WP.Topology.PlanarRegions.classics

end WP.V5.Spectral.NativeFullAssembly

namespace WP.V5.Spectral.OrientedFunnel

open WP WP.External WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next MeasureTheory Set Real
open WP.Geometry.ActualOrientedPrimitive
open scoped UpperHalfPlane

theorem joint_source_funnel_full_oriented_dictionary :
    ∀ (s : Waist) (f : ℝ→ℝ) (T : ℝ) (_hcut : ∀x:ℝ,T < |x|→f x=0),
    let := actual_funnel_free s
    Summable (fun p:Primitive (actualFunnelGroup s)×ℕ=>
      ‖orientedRepetition (actualFunnelGroup s) (fun x=>(f x:ℂ)) p.1 p.2‖) ∧
    WP.V5.Spectral.NativeSLPrimitiveProof.actualSLFullOrbital (actualFunnelGroup s) f T=
      physicalOrientedOrbital f s.val :=
  source_funnel_full_oriented_dictionary G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)

end WP.V5.Spectral.OrientedFunnel

namespace WP.V5.Spectral.OrientedFunnel

open WP WP.External WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next MeasureTheory Set Real
open WP.Geometry.ActualOrientedPrimitive
open scoped UpperHalfPlane

theorem joint_source_weighted_oriented_orbital_integrable :
    ∀ (f : ℝ→ℝ) (T B : ℝ) (_hf : HuangTest f T B),
    IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital f s) (Ioi 0)
      volume :=
  source_weighted_oriented_orbital_integrable G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
      WP.Topology.PlanarRegions.classics

end WP.V5.Spectral.OrientedFunnel

namespace WP.V5.Spectral.OrientedFunnel

open WP WP.External WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.CriticalCountProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next MeasureTheory Set Real
open WP.Geometry.ActualOrientedPrimitive
open scoped UpperHalfPlane

theorem joint_source_correction_w2_full_oriented_orbital :
    ∀ (f : HuangTestSpace) (T B : ℝ) (_hf : HuangTest f T B),
    correctionW2 (G₀) (H₀) (U₀) f=
      ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital f s :=
  source_correction_w2_full_oriented_orbital G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    NativeFullAssembly.literal_core_geodesic_background WP.Topology.PlanarJordan.classics
      WP.Topology.PlanarRegions.classics

end WP.V5.Spectral.OrientedFunnel

namespace WP.V5.Spectral.NormalSourceMean

open WP.External Real Filter Finset Polynomial MeasureTheory
open scoped _root_.Topology

theorem joint_critical_actual_polynomial_trace_norm :
    ∃ L : ℝ, ∃ C₀ D₀ : ℕ, 1 ≤ L ∧ 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
      ∀ M : ℝ, 0 < M → ∃ σ : ℝ, 0 < σ ∧ 3 * σ * D₀ < 1 / 2 ∧
        ∀ᶠ g : ℕ in atTop, ∀ (n Q : ℕ) (p : Polynomial ℝ),
          1 ≤ n → 2 ≤ Q → (Q : ℝ) ≤ (g : ℝ) ^ σ →
          (n + 1 : ℝ) ≤ M * sqrt g → (Polynomial.X * p).natDegree ≤ Q →
          huangPolynomialRemainder (G₀) (H₀) (U₀) normalizedHuangBump g n Q p L ≤
            criticalPolynomialError C₀ D₀ g n Q * huangPolynomialNorm normalizedHuangBump p :=
  critical_actual_polynomial_trace_norm G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    normalizedHuangBump

end WP.V5.Spectral.NormalSourceMean

namespace WP.V5.Spectral.NormalSourceMean

open WP.External Real Filter MeasureTheory Polynomial DetectorProof

theorem joint_sublinear_actual_compact_low_count :
    ∀ (ε : ℝ) (_hε : 0 < ε) (_hquarter : ε < 1 / 4),
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ᶠ τ : ℝ in atTop, ∀ g n : ℕ, τ = (g : ℝ) / (n + 1 : ℝ) → n₀ ≤ n →
        Integrable (fun X => (huangPositiveCount (X₀) X (1 / 4 - ε) : ℝ)) (wpProbability (G₀) g
          n) ∧
        huangExpectedPositiveCount (G₀) (X₀) g n (1 / 4 - ε) ≤ C * (n + 1 : ℝ) ^ 2 / (g : ℝ) :=
  sublinear_actual_compact_low_count G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀) X₀ Λ₀
    normalizedHuangBump

end WP.V5.Spectral.NormalSourceMean

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving
open CriticalCountProof CriticalMeanProof CriticalMeanSource ActualTraceReview PhysicalEnergy
open Filter MeasureTheory
open scoped _root_.Topology CompactlySupported

theorem joint_exists_actual_source_critical_compact_mean_from_spectral_trace :
    ∃ V : ActualExceptionalRealization (G₀) (H₀) (U₀) normalizedHuangBump,
      ∀ (g n : ℕ → ℕ) (c : ℝ), Tendsto g atTop atTop → 0 < c →
        Tendsto (fun i => (n i : ℝ)/Real.sqrt (g i : ℝ)) atTop (𝓝 c) →
        RealizedMeanTarget (G₀) (H₀) (U₀) (X₀) normalizedHuangBump V g n c ∧ ∀ F :
          C_c(ActualOperator.LowEnergy,ℝ),
          (∀ᶠ i in atTop, Integrable (fun X => sourceEnergyStatistic (X₀) X F) (wpProbability
            (G₀) (g i) (n i))) ∧
          Tendsto (fun i => ∫ X, sourceEnergyStatistic (X₀) X F ∂wpProbability (G₀) (g i) (n i))
            atTop
            (𝓝 (c^2/2 * ∫ E : ActualOperator.LowEnergy, F E ∂physicalMeasure normalizedHuangBump
              V.eta)) :=
  exists_actual_source_critical_compact_mean_from_spectral_trace G₀ H₀ U₀ B₀ W₀
    (markedBoundarySource J₀) X₀ Λ₀ normalizedHuangBump

end WP.V5.Spectral.NormalSourceMean

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof
open scoped _root_.Topology

open CriticalMeanSource DetectorProof ActualTraceReview MeasureTheory Real Filter

theorem joint_exists_actual_source_critical_mean_realization :
    ∃ V : ActualExceptionalRealization (G₀) (H₀) (U₀) normalizedHuangBump,
      ∀ (S : SpectralGeometry (H₀)) (_R : HuangSpectralRealization (G₀) (H₀) (U₀) S)
        (g n : ℕ→ℕ) (c : ℝ), Tendsto g atTop atTop → 0<c →
        Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c) →
        RealizedMeanTarget (G₀) (H₀) (U₀) S normalizedHuangBump V g n c :=
  exists_actual_source_critical_mean_realization G₀ H₀ U₀ B₀ W₀ (markedBoundarySource J₀)
    normalizedHuangBump

end WP.V5.Spectral.NormalSourceMean
