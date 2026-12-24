import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Papers.WP.Proof.Probability.CompactVaguePairingLocalization
import Papers.WP.Proof.Probability.CompactVaguePairingFiniteMeasure
import Papers.WP.Proof.External.PointMeasureMappingClassics

/-!
# Bounded compact Borel pairings for the genuine vague topology

The pairing is measurable, and is continuous at every point measure that gives
full measure to continuity points of the test. A continuous compact cutoff
reduces continuity to the already verified weak topology of finite measures.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set
open scoped _root_.Topology NNReal

/-- A bounded compactly supported Borel test is a continuous vague pairing at
every measure that charges none of its discontinuities. -/
theorem pointMeasure_integral_continuousAt_of_ae_continuous
    (h : ℝ≥0 → ℝ) (hh : Measurable h)
    (hbound : ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C)
    (hsupport : ∃ K : Set ℝ≥0, IsCompact K ∧ Function.support h ⊆ K)
    (ξ : PointMeasure ℝ≥0) (hcont : ∀ᵐ x ∂ξ.toMeasure, ContinuousAt h x) :
    ContinuousAt (fun η : PointMeasure ℝ≥0 => ∫ x, h x ∂η.toMeasure) ξ := by
  obtain ⟨K, hK, hsub⟩ := hsupport
  obtain ⟨χ, hχ, hone⟩ := exists_compactVagueCutoff hK
  have ha : ∀ᵐ x ∂(compactVagueLocalization χ ξ : Measure ℝ≥0), ContinuousAt h x :=
    (compactVagueLocalization_absolutelyContinuous χ ξ).ae_le hcont
  have hc := continuousAt_integral_bounded_of_ae_continuous
    (compactVagueLocalization χ ξ) h hh hbound ha
  have ht := hc.comp (compactVagueLocalization_continuous χ hχ).continuousAt
  simpa only [Function.comp_def,
    compactVagueLocalization_integral_eq χ hχ h (hone.mono hsub)] using ht

/-- The exact stage-one compact Borel vague-pairing interface is a theorem. -/
theorem compactBorelVaguePairing : WP.External.CompactBorelVaguePairing := by
  intro h hh hbound hsupport
  exact ⟨pointMeasure_integral_measurable hh,
    fun ξ hcont => pointMeasure_integral_continuousAt_of_ae_continuous
      h hh hbound hsupport ξ hcont⟩

end WP.Probability
