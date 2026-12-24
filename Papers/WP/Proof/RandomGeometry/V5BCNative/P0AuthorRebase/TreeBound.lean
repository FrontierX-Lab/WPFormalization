import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeTerm

/-! Domination for nonnegative tests, including arbitrary finite test sums. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

def SumControl {X : Type} (L : (X → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ (t : Finset Shape) (f : Shape → X → ℝ≥0∞) (g : X → ℝ≥0∞),
    (∀ x, ∑ i ∈ t, f i x ≤ g x) → ∑ i ∈ t, L (f i) ≤ L g

theorem sum_under {X Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    (t : Finset X) (f : X → Y → ℝ≥0∞) :
    ∑ i ∈ t, ∫⁻ y, f i y ∂μ ≤ ∫⁻ y, ∑ i ∈ t, f i y ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact le_trans (add_le_add le_rfl ih) (le_lintegral_add _ _)

theorem tree_control (θ : ℝ) (s : Shape) : SumControl (treeTerm θ s) := by
  intro t f g h
  unfold treeTerm
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  refine le_trans (sum_under t _) (lintegral_mono fun x => ?_)
  refine le_trans (sum_under t _) (lintegral_mono fun a => ?_)
  exact h (graft s x a)

theorem marked_control (S : ClassicalSpineSource FixedCutProduct.halfType)
    (θ : ℝ) (s : Shape) : SumControl (markedTerm S θ s) := by
  intro t f g h
  unfold markedTerm
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_right (mul_le_mul_right ?_ _) _
  apply Finset.sum_le_sum
  intro i _
  refine le_trans (sum_under t _) (lintegral_mono fun x => ?_)
  refine le_trans (sum_under t _) (lintegral_mono fun a => ?_)
  refine le_trans (sum_under t _) (lintegral_mono fun v => ?_)
  exact h (assemble s x i a v.val)

end WP.V5.Brownian.BC.P0AuthorRebase
