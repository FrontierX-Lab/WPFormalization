import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralDefinitions

noncomputable section
namespace WP.V5.DenseGeometry
open WP.RandomGeometry

/-- All-boundary symmetry divisor, kept as an exact scalar expression. -/
def allocationDivisor (l v w : ℕ) (p : Fin w → ℕ) : ℝ :=
  (l.factorial : ℝ) * (v.factorial : ℝ) * (w.factorial : ℝ) * 2 ^ v *
    ∏ i, (p i).factorial

/-- The exact holomorphic numerator series in R.5. No integration law is assumed. -/
def allocationNumerator (P : PsiTheory) (h l v w : ℕ)
    (p genera : Fin w → ℕ) (theta : ℝ) (z : ℂ) : ℂ :=
  let r := l + 2 * v + ∑ i, p i
  (∑ a ∈ Finset.range (Nat.floor (theta * (complexity h r : ℝ)) + 1),
    coeff (iteratedDeriv r (Phi P h)) a * z ^ a) *
      iteratedDeriv 1 (Phi P 0) z ^ l * iteratedDeriv 2 (Phi P 0) z ^ v *
        ∏ i, iteratedDeriv (p i) (Phi P (genera i)) z

/-- The coefficient expression bounding the original orbit integral in R.5.
This definition is not an equality with that geometric integral. -/
def allocationCoefficientFactor (P : PsiTheory) (g n h l v w : ℕ)
    (p genera : Fin w → ℕ) (theta : ℝ) : ℝ :=
  let r := l + 2 * v + ∑ i, p i
  (n : ℝ) / (physicalP ^ r * allocationDivisor l v w p) *
    realCoeff (allocationNumerator P h l v w p genera theta) n /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)

/-- The model standard deviation, with signed real genus arithmetic. -/
def parentSigma (g n : ℕ) : ℝ :=
  Real.sqrt ((2 * (g : ℝ) - 1) * euler Psi (primitiveSaddleX g n))

/-- The exact saddle evaluation in R.8, without the unspecified multiplicative C. -/
def allocationSaddleValue (P : PsiTheory) (g n h l v w : ℕ)
    (p genera : Fin w → ℕ) (theta : ℝ) : ℝ :=
  let r := l + 2 * v + ∑ i, p i
  let x := primitiveSaddleX g n
  (n : ℝ) * parentSigma g n / (physicalP ^ r * x * allocationDivisor l v w p) *
    (truncatedMarkedF P h r theta x * markedF P 0 1 x ^ l * markedF P 0 2 x ^ v *
      ∏ i, markedF P (genera i) (p i) x) / markedF P g 1 x

end WP.V5.DenseGeometry
