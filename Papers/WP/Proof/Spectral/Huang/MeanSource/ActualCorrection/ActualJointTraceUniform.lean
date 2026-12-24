import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.MovingTraceUniform
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization

/-! Uniform K.3 for the actual WP family with its common marked bordered source. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.AmbientSpectral WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.CriticalMeanSource WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.NormalSourceMean WP.V5.Spectral.ActualMovingTests
open WP.V5.Spectral.SmoothCertificate
open Real Filter MeasureTheory Set Asymptotics
open scoped _root_.Topology

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "MI₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
local notation "M₀" => markedBoundaryCarrier AC₀ J₀ MI₀
local notation "S₀" => actualJointSpectralGeometry
local notation "R₀" =>
  AmbientSpectralRealization.toLegacy (A := M₀) actualJointSpectralRealization

set_option maxHeartbeats 2600000 in
-- Resolve the common moduli family across the trace and marked bordered source.
/-- The K.3 trace estimate for any fixed bump on the actual WP family. -/
theorem actual_joint_trace_uniform_K3 (b : HuangBump) :
    ∃ d : HuangPolynomialData G₀ H₀ M₀ b, ∃ V : ActualExceptionalRealization G₀ H₀ M₀ b,
      V.extension.exponent = d.degreeExponent ∧
      ∃ (c₃ : ℕ) (I bf : ℝ), 2 ≤ c₃ ∧ 0 ≤ I ∧ 0 ≤ bf ∧
        MovingFirstMomentAt G₀ H₀ M₀ B₀ W₀ b d c₃ I bf ∧
      ∀ M : ℕ → ℝ, (∀ r, 0 ≤ M r) → ∃ C : ℝ, 1 ≤ C ∧
      ∀ n : ℕ → ℕ, Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0) →
        (∀ᶠ g in atTop, 0 < cuspScale g (n g)) →
        ((fun g => log (1 / cuspScale g (n g))) =o[atTop] fun g => log (g : ℝ)) →
      ∀ σ : ℝ, 0 < σ →
        σ < min ((2 * ((max d.degreeExponent (3*c₃) : ℕ) : ℝ))⁻¹)
          (min ((6 * (d.degreeExponent : ℝ))⁻¹) (1/4)) →
      ∀ ξ : ℕ → ℝ → ℝ,
        (∀ g, ContDiff ℝ (⊤:ℕ∞) (ξ g)) →
        (∀ g x, x∈Icc 0 (1:ℝ) → ξ g x=0) →
        (∀ r, ∀ᶠ g in atTop, compactDerivativeNorm (huangMultiplierA b) r (ξ g)≤
          M r/(cuspScale g (n g))^(2*r)) →
      ∀ᶠ g in atTop,
        ∀ hg : 3≤g,
        let hs : WP.Stable g (n g) := by unfold WP.Stable; omega
        let E := V.extension
        let a := huangMultiplierA b
        let m := 2*d.degreeExponent+2
        let Q := huangPowerDegree σ g
        let c := cuspScale g (n g)
        let D_X (X : (G₀).Moduli g (n g) (fun _=>0)) :=
          smoothRemovedTrace M₀ B₀ W₀ S₀ R₀ g (n g) hs X b d.length Q (fun x=>x*ξ g x)
        let T₂ := E.functional 3 (ξ g)-2*E.functional 2 (ξ g)+E.functional 1 (ξ g)
        Integrable D_X (wpProbability G₀ g (n g)) ∧
        |(∫ X,D_X X ∂wpProbability G₀ g (n g))-((Nat.choose (n g) 2:ℝ)/g)*T₂|≤
          C*(((g:ℝ)+(n g:ℝ)*(Q:ℝ)^2)*error a (ξ g) 0 Q+
            ((n g+1:ℝ)^2/g)*error a (ξ g) m Q+
            ((n g+1:ℝ)/g)/(c^(2*m))+
            (n g+1:ℝ)^3*(Q:ℝ)^(3*d.degreeExponent)/(g:ℝ)^2+
            ((n g+1:ℝ)^2/g)*(1/2:ℝ)^Q+
            (n g:ℝ)/(surfaceArea g (n g)*truncationHeight d.length Q)) := by
  exact original_moving_trace_uniform_K3 G₀ H₀ M₀ B₀ W₀ (markedBoundarySource J₀) S₀ R₀ b

end WP.V5.GenuineChildCut
