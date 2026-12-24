import Papers.WP.Proof.Local.Targets.ClassicalQuotientBall
import Papers.WP.Proof.Local.QuotientClassBorel.Exhaustion
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! The existing, source35-reviewed ordinary all-radius quotientBall Borel
head is the ONLY Chabauty-to-quotient input. Whole-class Borel is now a proved
limit consequence, rather than another ordinary leaf or a new source field. -/
noncomputable section
set_option autoImplicit false
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
  WP.V5.MeasuredGeometry.CompactGlobal WP.V5.Local.Statements
open MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.QuotientClassBorel

theorem measurable_quotientClass_proved (C : QuotientClassicalGeometry) :
    Measurable (quotientClass C) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  apply measurable_of_tendsto_metrizable
    (f := fun n : ℕ => fun Gamma => compactToProperClass (quotientBall C Gamma (n : ℝ≥0)))
  · intro n
    exact measurable_compactToProperClass.comp (measurable_quotientBall C (n : ℝ≥0))
  · rw [tendsto_pi_nhds]
    intro Gamma
    exact ballClass_toProper_tendsto (quotientPointed C Gamma)

end WP.V5.Local.QuotientClassBorel
