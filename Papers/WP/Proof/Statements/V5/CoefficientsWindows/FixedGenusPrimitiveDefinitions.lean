import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusPrimitiveData
import Papers.WP.Proof.Volumes.FixedGenusCuspRate

/-! The fixed-genus Manin–Zograf asymptotic in the original WP normalization. -/

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open Filter Asymptotics WP.External
open scoped Topology

/-- At fixed genus the normalized pure cusp volume tends to a positive
constant with an inverse-square-root remainder. -/
theorem fixed_genus_cusp_asymptotic (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      (fun n : ℕ => cuspVolume G g n / fixedGenusCuspScale g n - B)
        =O[atTop] (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) :=
  WP.FixedGenus.fixed_genus_cusp_inverse_sqrt_rate P G g

end WP.Task2.CoefficientsWindows
