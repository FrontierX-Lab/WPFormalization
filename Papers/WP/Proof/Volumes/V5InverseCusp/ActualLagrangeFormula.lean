import Papers.WP.Proof.External.V5InverseAnalyticInputs
import Papers.WP.Proof.Volumes.CriticalModelLens

/-! Apply independently published analytic Lagrange inversion to the original
X and its already constructed actual planar inverse. Every normal analytic,
origin normalization and inverse-germ prerequisite is discharged here. -/
noncomputable section
namespace WP.V5.Stage1.InverseCusp
open WP WP.Analysis WP.PositiveConvolution Set Filter
open scoped Topology

lemma actual_lagrange_formula (P : PsiTheory) :
    ∀ k : ℕ, 1 ≤ k → WP.coeff (planarInverse P) k = (k:ℂ)⁻¹*
      WP.coeff (fun y : ℂ => if y=0 then 1 else (y/X y)^k) (k-1) := by
  apply Classical.analytic_lagrange_normalized X (planarInverse P)
    (X_differentiable.analyticAt 0) (planarInverse_analyticAt P 0 (by simpa using critical_x_pos))
    (by simp [X]) (by simpa using iteratedDeriv_X_succ_zero 0) (planarInverse_zero P)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) critical_x_pos] with z hz
  exact X_planarInverse_eq P z (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

end WP.V5.Stage1.InverseCusp
