import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantGeometricLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantGeometric
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiEvaluation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantComplexSelbergSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CanonicalGeometricMellin
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantSelbergLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantOrbitalMellinSource
import Papers.WP.Proof.Spectral.RegularizedHeatSource.GeometricMellinDerivative
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The geometric determinant, Mellin continuation and Selberg derivative on the same WP family.
  -/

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
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.SharpFirstMoment
open WP.V5.AmbientSpectral
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource WP.Task2.CoefficientsWindows
open scoped _root_.Topology

theorem joint_actual_wp_cusp_density_determinant :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0≤θ)
    (_hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)),
    (∀ q : ℝ, 0≤q → IntegrableOn (fun t => wpOrbitalHeatLimit (U₀).bordered q t/t) (Ioi 0) ∧
      0<wpOrbitalHeatLimitIntegral (U₀).bordered q) ∧
    ContinuousOn (wpOrbitalHeatLimitIntegral (U₀).bordered) (Ici 0) ∧
    Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _=>0),
      |Real.log (deriv (actualWpSelbergLocalAnalytic (W₀) X) 1).re/(ns
        i:ℝ)+wpOrbitalHeatLimitIntegral (U₀).bordered θ|
      ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _=>0),
      |actualWpGeometricLogDeterminant (W₀) X / surfaceArea (gs i) (ns i) -
        (hyperbolicPlaneDeterminantDensity-wpOrbitalHeatLimitIntegral (U₀).bordered
          θ/(2*Real.pi*(1+2*θ)))|
      ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) ∧
    hyperbolicPlaneDeterminantDensity-wpOrbitalHeatLimitIntegral (U₀).bordered
      θ/(2*Real.pi*(1+2*θ)) <
      hyperbolicPlaneDeterminantDensity :=
  actual_wp_cusp_density_determinant T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀ actualJointSpectralRealization
    μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.DetectorProof
open WP.V5.Stage1.OrbitalGaussian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane

theorem joint_actual_wp_geometric_log_determinant_eq :
    ∀ {g n : ℕ} (_hs : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _=>0)),
    actualWpGeometricLogDeterminant (W₀) X =
      surfaceArea g n*hyperbolicPlaneDeterminantDensity +
        Real.log (deriv (actualWpSelbergLocalAnalytic (W₀) X) 1).re :=
  actual_wp_geometric_log_determinant_eq W₀ Γ₀ E₀ e₀

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory ProbabilityTheory Real WP.Task2.CoefficientsWindows
open scoped _root_.Topology ENNReal NNReal

theorem joint_hyperbolic_plane_mellin_density_proved :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ)∈U ∧ (1 : ℂ)∉U ∧
      {w : ℂ | 1<w.re}⊆U ∧ ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ U ∧
        (∀ w : ℂ, 1<w.re →
          ζ w=(Complex.Gamma w)⁻¹ *
            ∫ t in Ioi (0 : ℝ), (t : ℂ)^(w-1)*hyperbolicPlaneHeatDensity t) ∧
        -(deriv ζ (0 : ℂ)).re=hyperbolicPlaneDeterminantDensity :=
  hyperbolic_plane_mellin_density_proved

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane

theorem joint_actual_wp_selberg_complex_continuation :
    ∀ {g n : ℕ} (hs : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _=>0)),
    AnalyticAt ℂ (actualWpSelbergLocalAnalytic (W₀) X) 1 ∧
      actualWpSelbergLocalAnalytic (W₀) X 1 = 0 ∧
      HasDerivAt (actualWpSelbergLocalAnalytic (W₀) X)
        (Complex.ofReal (Real.exp (Real.eulerMascheroniConstant-actualWpOrbitalHeatIntegral (W₀)
          X))) 1 ∧
      ∀ᶠ s : ℂ in 𝓝[{z : ℂ | 1<z.re}] 1,
        actualWpSelbergLocalAnalytic (W₀) X s =
          actualOrientedSelbergEuler (sourceLift (W₀) g n hs X).group s :=
  actual_wp_selberg_complex_continuation W₀ Γ₀ E₀ e₀

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.DetectorProof
open WP.V5.Stage1.OrbitalGaussian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane

theorem joint_canonical_wp_geometric_mellin_continuation :
    ∀ {g n : ℕ} (_hs : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _=>0)),
    IsOpen geometricMellinDomain ∧ IsPreconnected geometricMellinDomain ∧
      (0:ℂ) ∈ geometricMellinDomain ∧ (1:ℂ) ∉ geometricMellinDomain ∧
      {w : ℂ | 1 < w.re} ⊆ geometricMellinDomain ∧
      DifferentiableOn ℂ (actualWpGeometricMellinContinuation (W₀) X) geometricMellinDomain ∧
      ∀ w : ℂ, 1<w.re →
        actualWpGeometricMellinContinuation (W₀) X w = canonicalWpGeometricMellinIntegral (W₀)
          (Γ₀) (E₀) X w :=
  canonical_wp_geometric_mellin_continuation W₀ Γ₀ E₀ e₀

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology

theorem joint_actual_wp_selberg_log_derivative_L1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0≤θ)
    (_hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)),
    (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _=>0) =>
      Real.log (deriv (actualWpSelbergLocalAnalytic (W₀) X) 1).re/(ns i:ℝ)) (wpProbability (G₀)
        (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _=>0),
      |Real.log (deriv (actualWpSelbergLocalAnalytic (W₀) X) 1).re/(ns
        i:ℝ)+wpOrbitalHeatLimitIntegral (U₀).bordered θ|
      ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) :=
  actual_wp_selberg_log_derivative_L1 T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀ actualJointSpectralRealization
    μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.SharpFirstMoment
open WP.V5.AmbientSpectral
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource WP.Task2.CoefficientsWindows
open scoped _root_.Topology

theorem joint_actual_wp_geometric_log_determinant_L1 :
    ∀ (gs ns : ℕ → ℕ) (_hn : Tendsto ns atTop atTop)
    (θ : ℝ) (_hθ : 0≤θ)
    (_hRate : Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ)),
    (∀ᶠ i in atTop, Integrable (fun X : (G₀).Moduli (gs i) (ns i) (fun _=>0) =>
      actualWpGeometricLogDeterminant (W₀) X / surfaceArea (gs i) (ns i)) (wpProbability (G₀)
        (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _=>0),
      |actualWpGeometricLogDeterminant (W₀) X / surfaceArea (gs i) (ns i) -
        (hyperbolicPlaneDeterminantDensity-wpOrbitalHeatLimitIntegral (U₀).bordered
          θ/(2*Real.pi*(1+2*θ)))|
      ∂wpProbability (G₀) (gs i) (ns i)) atTop (𝓝 0) :=
  actual_wp_geometric_log_determinant_L1 T₀ A₀ AC₀ B₀ W₀ Γ₀ E₀ e₀ X₀
    actualJointSpectralRealization μ₀ (D₀).slices (U₀).bordered (D₀).native

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology

theorem joint_actual_wp_selberg_derivative_log :
    ∀ {g n : ℕ} (_hs : WP.Stable g n) (X : (G₀).Moduli g n (fun _=>0)),
    0 < (deriv (actualWpSelbergLocalAnalytic (W₀) X) 1).re ∧
      Real.log (deriv (actualWpSelbergLocalAnalytic (W₀) X) 1).re =
        Real.eulerMascheroniConstant-actualWpOrbitalHeatIntegral (W₀) X :=
  actual_wp_selberg_derivative_log W₀ Γ₀ E₀ e₀

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane

theorem joint_actual_wp_orbital_heat_mellin_entire :
    ∀ {g n : ℕ} (hs : WP.Stable g n)
    (X : (G₀).Moduli g n (fun _=>0)),
    (∀ w : ℂ, AnalyticAt ℂ (orientedOrbitalHeatMellin (sourceLift (W₀) g n hs X).group) w) ∧
      orientedOrbitalHeatMellin (sourceLift (W₀) g n hs X).group 0 =
        Complex.ofReal (actualWpOrbitalHeatIntegral (W₀) X) :=
  actual_wp_orbital_heat_mellin_entire W₀ Γ₀ E₀ e₀

end WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Stage1.RegularizedHeat

open WP.Task2.CoefficientsWindows

theorem joint_geometric_mellin_derivative_normalization :
    ∀ (J plane : ℂ → ℂ) (_hJ : DifferentiableAt ℂ J 0) (_hPlane : DifferentiableAt ℂ plane 0)
    (_hDensity : -(deriv plane 0).re = hyperbolicPlaneDeterminantDensity) (area : ℝ),
    -(deriv (fun w : ℂ => (area:ℂ)*plane w+(w*J w-1)/Complex.Gamma (1+w)) 0).re =
      area*hyperbolicPlaneDeterminantDensity+Real.eulerMascheroniConstant-(J 0).re :=
  geometric_mellin_derivative_normalization

end WP.V5.Stage1.RegularizedHeat
