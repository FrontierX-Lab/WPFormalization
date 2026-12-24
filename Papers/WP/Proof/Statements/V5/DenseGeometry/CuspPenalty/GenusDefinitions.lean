import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.AllocationDefinitions

noncomputable section
namespace WP.V5.DenseGeometry

/-- Full complementary-genus sum of the scalar saddle evaluations. -/
def allocationGenusSum (P : PsiTheory) (g n h l v w : ℕ)
    (p : Fin w → ℕ) (theta : ℝ) : ℝ :=
  let r := l + 2 * v + ∑ i, p i
  ∑ genera : Fin w → Fin (g + 1),
    if (∀ i, 1 ≤ complexity (genera i).val (p i)) ∧
      g + l + v + w = h + (∑ i, (genera i).val) + r then
      allocationSaddleValue P g n h l v w p (fun i => (genera i).val) theta
    else 0

end WP.V5.DenseGeometry
