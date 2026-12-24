import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.LocalCountArea
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges

/-! The local count using the closed differential graph on the original lifted surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.PositiveBudgets
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.AmbientSpectral
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.FixedTypeIntegrability WP.V5.Spectral.DetectorProof
open MeasureTheory Set Filter
open scoped ENNReal
universe u v w

/-- Equation (V.6) with the graph certificate supplied by the original operator itself. -/
theorem compact_actual_positive_local_count_closed
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
    {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ t : ℝ, t < 1 / 4 →
      ∀ g : ℕ, N ≤ g → ∀ n : ℕ, (n : ℝ) / (g : ℝ) ∈ K → ∀ hs : Stable g n,
      Measurable (fun X : G.Moduli g n (fun _ => 0) =>
        ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
          (ActualOperator.closedDifferentialGraph_singleValued _) {e | e.val ≤ t}) ∧
      Integrable (fun X : G.Moduli g n (fun _ => 0) =>
        (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
          (ActualOperator.closedDifferentialGraph_singleValued _) {e | e.val ≤ t}).toReal)
        (wpProbability G g n) ∧
      (∫ X : G.Moduli g n (fun _ => 0),
        (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
          (ActualOperator.closedDifferentialGraph_singleValued _) {e | e.val ≤ t}).toReal
        ∂wpProbability G g n) ≤ C * (g : ℝ) := by
  exact compact_actual_positive_local_count_of_area A B W S RH
    (fun g n hs X => ActualOperator.closedDifferentialGraph_singleValued
      (sourceLift W g n hs X).group) K hK hpos

end WP.V5.Spectral.PositiveBudgets
