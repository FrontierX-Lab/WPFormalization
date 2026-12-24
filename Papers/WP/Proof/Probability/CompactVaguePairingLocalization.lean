import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UrysohnsLemma

/-!
# Localization of a genuine vague point measure

Multiplication by a nonnegative continuous compactly supported cutoff maps the
project's original vague point-measure space continuously to finite measures with
their weak topology. No metrization of the vague space is used.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set
open scoped _root_.Topology ENNReal NNReal CompactlySupported

/-- Multiplication by a continuous compactly supported nonnegative density. -/
def compactVagueLocalization (χ : C_c(ℝ≥0, ℝ)) (ξ : PointMeasure ℝ≥0) :
    FiniteMeasure ℝ≥0 := by
  let μ := ξ.toMeasure.withDensity (fun x => ENNReal.ofReal (χ x))
  have hi : Integrable (fun x => χ x) ξ.toMeasure :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity
    ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.hasFiniteIntegral).ne
  exact ⟨μ, this⟩

@[simp] theorem compactVagueLocalization_toMeasure (χ : C_c(ℝ≥0, ℝ))
    (ξ : PointMeasure ℝ≥0) :
    (compactVagueLocalization χ ξ : Measure ℝ≥0) =
      ξ.toMeasure.withDensity (fun x => ENNReal.ofReal (χ x)) := rfl

/-- Integration against a localized measure is multiplication of the test by the cutoff. -/
theorem compactVagueLocalization_integral (χ : C_c(ℝ≥0, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (ξ : PointMeasure ℝ≥0) (g : ℝ≥0 → ℝ) :
    (∫ x, g x ∂(compactVagueLocalization χ ξ : Measure ℝ≥0)) =
      ∫ x, χ x * g x ∂ξ.toMeasure := by
  have hm : Measurable (fun x => ENNReal.ofReal (χ x)) := by fun_prop
  rw [compactVagueLocalization_toMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (hχ _), smul_eq_mul]

/-- The localization map is continuous for the actual compact-test vague topology. -/
theorem compactVagueLocalization_continuous (χ : C_c(ℝ≥0, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) : Continuous (compactVagueLocalization χ) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  let test : C_c(ℝ≥0, ℝ) :=
    ⟨⟨fun x => χ x * g x, χ.continuous.mul g.continuous⟩, χ.hasCompactSupport.mul_right⟩
  have hc : Continuous (fun ξ : PointMeasure ℝ≥0 =>
      fun f : C_c(ℝ≥0, ℝ) => ∫ x, f x ∂ξ.toMeasure) := continuous_induced_dom
  have ht := (continuous_apply test).comp hc
  change Continuous (fun ξ : PointMeasure ℝ≥0 => ∫ x, χ x * g x ∂ξ.toMeasure) at ht
  simpa only [compactVagueLocalization_integral χ hχ] using ht

/-- The localized measure is absolutely continuous with respect to the original measure. -/
theorem compactVagueLocalization_absolutelyContinuous (χ : C_c(ℝ≥0, ℝ))
    (ξ : PointMeasure ℝ≥0) :
    (compactVagueLocalization χ ξ : Measure ℝ≥0) ≪ ξ.toMeasure :=
  withDensity_absolutelyContinuous _ _

/-- A compact set admits a nonnegative compact continuous cutoff equal to one on it. -/
theorem exists_compactVagueCutoff {K : Set ℝ≥0} (hK : IsCompact K) :
    ∃ χ : C_c(ℝ≥0, ℝ), (∀ x, 0 ≤ χ x) ∧ EqOn χ 1 K := by
  obtain ⟨χ, hone, _, hcompact, hbound⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  exact ⟨⟨χ, hcompact⟩, fun x => (hbound x).1, hone⟩

/-- If the cutoff is one on the support, localization preserves the desired pairing. -/
theorem compactVagueLocalization_integral_eq (χ : C_c(ℝ≥0, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (h : ℝ≥0 → ℝ)
    (hone : EqOn χ 1 (Function.support h)) (ξ : PointMeasure ℝ≥0) :
    (∫ x, h x ∂(compactVagueLocalization χ ξ : Measure ℝ≥0)) =
      ∫ x, h x ∂ξ.toMeasure := by
  rw [compactVagueLocalization_integral χ hχ]
  congr 1
  funext x
  by_cases hx : h x = 0
  · simp [hx]
  · rw [hone hx]
    simp

end WP.Probability
