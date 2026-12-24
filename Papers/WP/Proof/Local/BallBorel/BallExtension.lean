import Papers.WP.Proof.Local.BallBorel.GeneratedSurface
import Papers.WP.Proof.Local.Targets.ClassicalQuotientBall

/-! Literal actual generated-subgroup quotient-ball evaluation, with zero on
the bad locus. Borel claims explicitly retain the existing ordinary quotient-
ball dictionary and the classical Chabauty second-countability premise. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal BigOperators Classical
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Factorial WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

def extendBallObservable (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (q : Configuration PSL2) : ℝ :=
  if h : ValidGenerated q then F (quotientBall C (generatedSurface ⟨q, h⟩) r) else 0

@[simp] theorem extendBallObservable_good (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (q : GoodConfiguration) :
    extendBallObservable C r F q.val = F (quotientBall C (generatedSurface q) r) := by
  simp only [extendBallObservable, dite_eq_left q.property]

theorem extendBallObservable_bad (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (q : Configuration PSL2) (hq : ¬ValidGenerated q) :
    extendBallObservable C r F q = 0 := by
  simp only [extendBallObservable, dite_eq_right hq]

theorem extendBallObservable_bound (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (M : ℝ) (hM : 0 ≤ M) (hF : ∀ b, |F b| ≤ M)
    (q : Configuration PSL2) : |extendBallObservable C r F q| ≤ M := by
  unfold extendBallObservable
  split_ifs
  · exact hF _
  · simpa only [abs_zero] using hM

theorem measurable_extendBallObservable [SecondCountableTopology SubgroupState]
    (C : QuotientClassicalGeometry) (r : ℝ≥0) (F : CompactGHP → ℝ)
    (hF : Measurable F) : Measurable (extendBallObservable C r F) := by
  have hgood : Measurable (fun q : GoodConfiguration =>
      F (quotientBall C (generatedSurface q) r)) :=
    hF.comp ((measurable_quotientBall C r).comp measurable_generatedSurface)
  exact hgood.dite measurable_const measurableSet_goodConfiguration

theorem bounded_borel_extension_on_generated_groups
    [SecondCountableTopology SubgroupState]
    (C : QuotientClassicalGeometry) (r : ℝ≥0) (F : CompactGHP → ℝ)
    (hF : Measurable F) (hB : ∃ M : ℝ, ∀ b, |F b| ≤ M) :
    ∃ E : Configuration PSL2 → ℝ, Measurable E ∧
      (∃ M : ℝ, ∀ q, |E q| ≤ M) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ b, |F b| ≤ M) → ∀ q, |E q| ≤ M) ∧
      (∀ q : GoodConfiguration, E q.val = F (quotientBall C (generatedSurface q) r)) ∧
      (∀ q, ¬ValidGenerated q → E q = 0) := by
  refine ⟨extendBallObservable C r F, measurable_extendBallObservable C r F hF, ?_,
    fun M hM hBound q => extendBallObservable_bound C r F M hM hBound q,
    fun q => extendBallObservable_good C r F q,
    fun q hq => extendBallObservable_bad C r F q hq⟩
  obtain ⟨M, hM⟩ := hB
  exact ⟨max M 0, fun q => extendBallObservable_bound C r F (max M 0)
    (le_max_right _ _) (fun b => (hM b).trans (le_max_left _ _)) q⟩

end WP.V5.Local.BallBorel
