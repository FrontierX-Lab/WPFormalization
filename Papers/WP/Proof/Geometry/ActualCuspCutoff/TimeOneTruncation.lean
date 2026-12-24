import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneCompactField
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneClamp

/-! Smooth compact radial approximations at each positive Abel parameter. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

open WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact

theorem integrand_smooth : ContDiffOn ℝ ∞ integrand (Ioi 1) := by
  have ha := Real.contDiffOn_arcosh (n := ∞)
  have hs : ContDiffOn ℝ ∞ (fun x => Real.sinh (Real.arcosh x)) (Ioi 1) :=
    Real.contDiff_sinh.comp_contDiffOn ha
  have h := ha.div hs (fun x hx => (Real.sinh_pos_iff.mpr (Real.arcosh_pos hx)).ne')
  exact h.mul (Real.contDiff_exp.comp_contDiffOn ((ha.pow 2).neg.div_const 4))

def truncation (n : ℕ) {w : ℝ} (hw : 0 < w) : RadialWindow where
  shape := fun x => Real.smoothTransition (n + 2 - x) * integrand (x + w ^ 2)
  radius := Real.arcosh (n + 2)
  positive := Real.arcosh_pos (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  smooth := by
    refine (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id)).contDiffOn.mul ?_
    exact integrand_smooth.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun x hx => lt_add_of_le_of_pos hx (sq_pos_of_pos hw))
  vanishes := by
    intro x hx
    rw [Real.cosh_arcosh (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hx
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), zero_mul]

theorem truncation_bound (n : ℕ) {w : ℝ} (hw : 0 < w) (p q : ℍ) :
    ‖pointKernel (truncation n hw) p q‖ ≤
      Real.exp 81 * (Real.cosh (dist p q) ^ 8)⁻¹ * (1 + w ^ 2)⁻¹ := by
  apply le_trans _ (integrand_bound (Real.one_le_cosh _) w)
  change ‖Real.smoothTransition _ * integrand _‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

theorem truncation_eventually {w : ℝ} (hw : 0 < w) (p q : ℍ) :
    ∀ᶠ n : ℕ in atTop, pointKernel (truncation n hw) p q =
      integrand (Real.cosh (dist p q) + w ^ 2) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.cosh (dist p q))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : 1 ≤ (n : ℝ) + 2 - Real.cosh (dist p q) := by
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  simp only [pointKernel,truncation,Real.smoothTransition.one_of_one_le h,one_mul]

end WP.V5.Spectral.PlanarCutoffs.TimeOne
