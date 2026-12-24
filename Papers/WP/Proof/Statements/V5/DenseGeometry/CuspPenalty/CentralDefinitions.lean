import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

noncomputable section
namespace WP.V5.DenseGeometry

/-- Literal coefficient truncation used for the central penalized region. -/
def truncatedMarkedF (P : PsiTheory) (h r : ℕ) (theta x : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (Nat.floor (theta * (complexity h r : ℝ)) + 1),
    realCoeff (iteratedDeriv r (Phi P h)) a * x ^ a

end WP.V5.DenseGeometry
