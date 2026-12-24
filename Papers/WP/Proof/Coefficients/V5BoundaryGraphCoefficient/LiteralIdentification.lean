import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ProductEvaluation

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open Set WP.External WP.Task2.CoefficientsWindows

/-- The literal complex EGF of the same actual boundary coefficients. -/
def boundaryComplexValue (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (boundaryCoefficient P G g p L j : ℂ) * z^j

lemma stable_boundary_complex_identification (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ) (z : ℂ) :
    boundaryComplexValue P G g p L z = geometricBoundaryGenerating P G g p L z := by
  unfold boundaryComplexValue geometricBoundaryGenerating
  apply tsum_congr
  intro j
  have hsj : Stable g (p + j) := by unfold Stable at *;omega
  rw [boundaryCoefficient,ite_eq_left hsj]
  push_cast
  ring

lemma boundary_complex_real_identification (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hp : 1 ≤ p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    boundaryComplexValue P G g p L (x : ℂ) = Complex.ofReal (singleBoundaryValue P G g p L x) := by
  have hs := (single_boundary_hasSum P G g p hp L hL x hx).mapL Complex.ofRealCLM
  have ht : HasSum (fun j => (boundaryCoefficient P G g p L j : ℂ) * (x : ℂ)^j)
      (Complex.ofReal (singleBoundaryValue P G g p L x)) := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow] using hs
  exact ht.tsum_eq

/-- The parent coefficient uses the same actual cusp volume of G, with the
exact (n-1)! denominator and the original power of 2*pi^2. -/
lemma parent_coefficient_geometric (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hn : 1 ≤ n) (hs : Stable g n) :
    realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) =
      cuspVolume G g n / ((2*Real.pi^2)^(dimension g n) * ((n - 1).factorial : ℝ)) := by
  have he : 1 + (n - 1) = n := by omega
  have hs' : Stable g (1 + (n - 1)) := by simpa only [he] using hs
  simpa only [he] using cusp_coefficient_geometric P G g 1 (n - 1) hs'

end WP.V5.Stage1.BoundaryGraph
