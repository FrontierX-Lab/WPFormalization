import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeResidualIntegrability
import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistCutoffAsymptotic
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeTruncatedModelMean
import Papers.WP.Proof.Spectral.Hecke.Profile.EdgeProfileProperties
import Mathlib
import Papers.WP.Proof.Geometry.HyperbolicAxis
import Papers.WP.Proof.Spectral.Funnel.WordDefinitions
import Papers.WP.Proof.Spectral.Funnel.Word.FunnelWordBound

/-! Actual Hecke transformations on Mathlib's Poincare upper half-plane.
Taking the image in permutations removes the ineffective SL(2,R) centre.
The exponent is an actual Poincare-series abscissa, never an arbitrary beta.
The quotient set below does not assert its missing metric/Laplacian realization. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter Real
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

/-- Equation 15.8 with the source's actual parabolic generators and the
literal hyperbolic translation length, not an arbitrary length assignment. -/
theorem funnel_word (s : ℝ) (hs : 0 < s) (q : ℕ) (hq : 1 ≤ q)
    (m n : Fin q → ℤ) (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0) :
    (q : ℝ) * s + 2 * ∑ i : Fin q, log |(m i : ℝ) * (n i : ℝ)| ≤
      hyperbolicTranslationLength (alternatingWord s m n) := by
  exact WP.V5.Spectral.FunnelWordProof.funnel_word_proved s hs q hq m n hm hn

/-- The exact large-Hecke deficit claim, with all endpoint/tail conclusions. -/
theorem edge_model_tail :
    (∃ C Y : ℝ, 0 < C ∧ 1 < Y ∧ ∀ y : ℝ, Y ≤ y →
      |edgeProfile y - y⁻¹| ≤ C * y ^ (-(3 / 2 : ℝ)) * log y) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → edgeProfile y ≤ C / (1 + y)) ∧
    IntegrableOn (fun y : ℝ => edgeProfile y - (1 + y)⁻¹) (Ici 0) := by
  exact WP.V5.Spectral.HeckeScalarProof.edge_model_tail_proved

/-- Continuity and finite H(t) are genuine facts about the explicit Hecke
profile, not defining fields. The measure remains extended-valued until this
finite-window assertion is supplied. -/
theorem edge_profile_properties :
    ContinuousOn edgeProfile (Ici 0) ∧ StrictAntiOn edgeProfile (Ici 0) ∧
    edgeProfile 0 = 1 / 4 ∧ Tendsto edgeProfile atTop (𝓝 0) ∧
    (∀ y : ℝ, 0 ≤ y → 0 < edgeProfile y ∧ edgeProfile y ≤ 1 / 4) ∧
    (∀ t : ℝ, 0 < t → t < 1 / 4 → edgeProfileTailMeasure t < ⊤) := by
  exact WP.V5.Spectral.HeckeProfileProof.edge_profile_properties_proved

/-- Exact threshold equation and large-waist asymptotic K.7. -/
theorem edge_waist_bound (a : ℝ) (ha : 0 < a) :
    (∀ c : ℝ, 0 < c → a * c ^ 2 < 1 / 4 →
      0 < edgeWaistCutoff a c ∧
      heckeDeficit (2 * cosh (edgeWaistCutoff a c / 4)) = a * c ^ 2) ∧
    Tendsto (fun c : ℝ => edgeWaistCutoff a c - (4 * log (1 / c) - 2 * log a))
      (𝓝[>] 0) (𝓝 0) := by
  exact WP.V5.Spectral.HeckeScalarProof.edge_waist_bound_proved a ha

/-- K.26 is a scalar integral of the actual Hecke exponent profile. -/
theorem edge_truncated_model_mean (χ : ℝ → ℝ) (hχ : IsMomentCutoff χ) :
    ∃ C b₀ : ℝ, 0 < C ∧ 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      |(∫ y in Ici (0 : ℝ), edgeProfile y * χ (edgeProfile y / b)) - log (1 / b)| ≤ C := by
  exact WP.V5.Spectral.HeckeScalarProof.edge_truncated_model_mean_proved χ hχ

end WP.V5.Task2.CriticalMoving
