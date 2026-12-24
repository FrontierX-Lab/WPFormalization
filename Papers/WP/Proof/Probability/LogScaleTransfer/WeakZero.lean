import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Vanishing tails for a weak limit equal to zero, with varying source spaces. -/
noncomputable section
namespace WP.Probability.LogScaleTransfer
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- A closed-set form of convergence in probability to a constant zero limit. -/
theorem tails_tendsto_zero_of_lawConverges_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q]
    (Y : (n : ℕ) → Ω n → ℝ)
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hLaw : WP.Probability.LawConverges P Y Q (fun _ => (0 : ℝ))) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε ≤ |Y n ω|}) atTop (𝓝 0) := by
  intro ε hε
  have hclosed : IsClosed {x : ℝ | ε ≤ |x|} :=
    isClosed_le continuous_const continuous_abs
  have hdist := (WP.Probability.lawConverges_iff_tendstoInDistribution
    P Y Q (fun _ => (0 : ℝ)) hY aemeasurable_const).mp hLaw
  have hbound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hdist.tendsto hclosed
  change limsup (fun n => (P n).map (Y n) {x : ℝ | ε ≤ |x|}) atTop ≤
    Q.map (fun _ => (0 : ℝ)) {x : ℝ | ε ≤ |x|} at hbound
  simp only [Measure.map_apply_of_aemeasurable (hY _) hclosed.measurableSet,
    Measure.map_apply_of_aemeasurable aemeasurable_const hclosed.measurableSet] at hbound
  have hempty : (fun _ : Ωlimit => (0 : ℝ)) ⁻¹' {x : ℝ | ε ≤ |x|} = ∅ := by
    ext ω
    simp [not_le_of_gt hε]
  rw [hempty, measure_empty] at hbound
  exact tendsto_of_le_liminf_of_limsup_le bot_le hbound

end WP.Probability.LogScaleTransfer
