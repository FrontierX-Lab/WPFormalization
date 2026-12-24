import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalKestenSignature
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.SourceTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Marginals
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelL2.PolynomialMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelMean.Centered

/-! The original fixed-start spine's post-first increments have
uniform absolute moments under its exact angular probability law. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot hiding halfType
open Common RootCone StationaryPath StationaryLabelPair StationaryLabelL2 FixedStartTail
open StationaryLabelMean SpineKernel
open WP.V5.Brownian.TerminalDictionary
open WP.Probability.SpineClassicalProposal

private theorem measurable_actualSpineIncrementAbsPow (k : ℕ) :
    Measurable (fun s : SpineStep => |stepLabelIncrement s| ^ k) := by
  convert (measurable_pair_increment.comp measurable_labelPair).abs.pow_const k using 1
  funext s
  rw [actual_step_increment_pair]
  rfl

/-- All original post-first raw increments have bounded moments of every
fixed polynomial order, uniformly in the original physical spine index. -/
theorem actualOriginalSpine_postFirstIncrement_absPow_lintegral_uniform
    (θ : SpineType) (S : ClassicalSpineSource θ) (k : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ j : ℕ,
      (∫⁻ ω, ENNReal.ofReal (|stepLabelIncrement (ω (j + 1))| ^ k)
        ∂sourceTrajectoryLaw θ S) ≤ B := by
  let f (s : SpineStep) := ENNReal.ofReal (|stepLabelIncrement s| ^ k)
  have hf : Measurable f := (measurable_actualSpineIncrementAbsPow k).ennreal_ofReal
  have hInt : (∫⁻ s, f s ∂stationaryStepLaw) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (measurable_actualSpineIncrementAbsPow k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s : SpineStep => pow_nonneg (abs_nonneg _) _)).mpr
      (actual_full_step_increment_abs_pow_integrable k)
  obtain ⟨C, _, hDom⟩ := actual_source_first_tail_dominated
  let C₀ := ENNReal.ofReal (C / H θ.val)
  refine ⟨C₀ * (∫⁻ s, f s ∂stationaryStepLaw),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hInt, ?_⟩
  have hTail : (sourceTrajectoryLaw θ S).map leftShift ≤ C₀ • stationaryRawLaw := by
    unfold sourceTrajectoryLaw
    rw [Measure.map_map measurable_leftShift_trajectory measurable_subtype_coe]
    exact hDom θ S
  intro j
  have hm : Measurable (fun ω : Trajectory => f (ω j)) := hf.comp (measurable_pi_apply j)
  calc
    _ = ∫⁻ ω, f (ω j) ∂(sourceTrajectoryLaw θ S).map leftShift :=
      (lintegral_map hm measurable_leftShift_trajectory).symm
    _ ≤ ∫⁻ ω, f (ω j) ∂C₀ • stationaryRawLaw := lintegral_mono' hTail le_rfl
    _ = C₀ * (∫⁻ s, f s ∂stationaryStepLaw) := by
      rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_map hf (measurable_pi_apply j),
        actual_stationary_full_step_marginal]

end WP.V5.Brownian.BC.OrdinaryOffspring
