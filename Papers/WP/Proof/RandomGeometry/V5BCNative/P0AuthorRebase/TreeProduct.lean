import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeDepth
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeBound

/-! Product comparison for two independently substituted subtrees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

def TestBound {X : Type} [MeasurableSpace X] (n : ℕ)
    (L : Shape → (X → ℝ≥0∞) → ℝ≥0∞) (μ : Measure X) : Prop :=
  ∀ A : X → ℝ≥0∞, Measurable A → ∑ s ∈ trees n, L s A ≤ ∫⁻ x, A x ∂μ

theorem branch_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {L : Shape → (X → ℝ≥0∞) → ℝ≥0∞} {R : Shape → (Y → ℝ≥0∞) → ℝ≥0∞}
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (hl : TestBound n L μ) (hr : TestBound n R ν) (hc : ∀ s, SumControl (L s))
    (B : X → Y → ℝ≥0∞) (hB : Measurable (uncurry B)) :
    ∑ p ∈ trees n ×ˢ trees n, L p.1 (fun a => R p.2 (B a)) ≤
      ∫⁻ a, ∫⁻ b, B a b ∂ν ∂μ := by
  rw [Finset.sum_product]
  refine le_trans ?_ (hl _ (hB.lintegral_prod_right (ν := ν)))
  apply Finset.sum_le_sum
  intro l _
  apply hc l
  intro a
  exact hr (B a) (hB.comp (measurable_const.prodMk measurable_id))

theorem sector_bound_sum {θ : ℝ} (n : ℕ) (F : Shape → Shape → ℝ≥0∞)
    (G : Shape → Shape → Angle → ℝ≥0∞) (H : Angle → ℝ≥0∞)
    (hF : ∀ l r, F l r ≤ ∫⁻ z in sector θ (Real.pi / 2), G l r z)
    (hG : ∀ z ∈ sector θ (Real.pi / 2), ∑ p ∈ trees n ×ˢ trees n, G p.1 p.2 z ≤ H z) :
    ∑ p ∈ trees n ×ˢ trees n, F p.1 p.2 ≤ ∫⁻ z in sector θ (Real.pi / 2), H z := by
  refine le_trans (Finset.sum_le_sum fun (p : Shape × Shape) _ => hF p.1 p.2) ?_
  refine le_trans (sum_under _ (fun (p : Shape × Shape) => G p.1 p.2)) (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem (sector_open θ (Real.pi / 2)).measurableSet] with z hz
  exact hG z hz

end WP.V5.Brownian.BC.P0AuthorRebase
