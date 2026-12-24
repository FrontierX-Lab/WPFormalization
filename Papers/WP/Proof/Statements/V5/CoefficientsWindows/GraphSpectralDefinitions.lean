import Mathlib
set_option autoImplicit false
noncomputable section
namespace WP.Task2.CoefficientsWindows

/-- Positive eigenvalue count of the genuine unweighted graph Laplacian. -/
def graphPositiveEigenvalueCount {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i =>
    0<(G.isHermitian_lapMatrix ℝ).eigenvalues i ∧
      (G.isHermitian_lapMatrix ℝ).eigenvalues i≤u)).card

end WP.Task2.CoefficientsWindows
