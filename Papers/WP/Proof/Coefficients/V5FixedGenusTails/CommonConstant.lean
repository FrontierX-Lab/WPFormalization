import Papers.WP.Proof.Coefficients.V5FixedGenusTails.Normalization
import Papers.WP.Proof.Volumes.FixedGenusCuspLeading

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.FixedGenusTails
open Filter WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.FixedGenusMarked
open scoped Topology

/-- One fixed-genus Manin--Zograf constant controls every fixed derivative
order, with the exact factor xc^(-p). No stability of the unextended type and
no positive power-law exponent is required. No growing-p uniformity is claimed. -/
theorem fixed_genus_all_markings_common_constant (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ,
      Tendsto (fun j : ℕ =>
        fixedGenusMarkedCoefficient P G g p j * xCritical^j /
          Real.rpow ((j : ℝ)+1) ((5*(g : ℝ)-5)/2+p-1))
        atTop (𝓝 (B/xCritical^p)) := by
  obtain ⟨B, hB, hlim⟩ := WP.FixedGenus.fixed_genus_cusp_positive_leading P G g
  refine ⟨B,hB,?_⟩
  intro p
  have hshift := hlim.comp (tendsto_add_atTop_nat p)
  have hprod := ((hshift.mul (factorial_ratio_tendsto p)).mul
    (shifted_power_ratio_tendsto p ((5*(g : ℝ)-7)/2))).div_const (xCritical^p)
  simp only [mul_one,Function.comp_def] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 3] with j hj
  exact (eventual_stable_normalization P G g p j (by unfold Stable;omega)).symm

end WP.V5.Stage1.FixedGenusTails
