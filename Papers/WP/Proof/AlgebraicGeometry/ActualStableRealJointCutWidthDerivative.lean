import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWidthSeries

/-! The same decay estimate holds for the derivative of the width. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery

namespace Width

theorem piece_deriv (B : ℕ → ℝ) (n : ℕ) (t : ℝ) {R C : ℝ}
    (hc : 0 ≤ C) (ht : ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ C)
    (hr : t ≤ n + 1 → R ≤ 1 + |B n|) :
    ‖fderiv ℝ (piece B n) t‖ * R ≤ (1 / 2 : ℝ) ^ n * C := by
  by_cases h : t ≤ n + 1
  · have hu : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
    have hg := ((hu.differentiable one_ne_zero (n + 1 - t)).hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub (n + 1))).const_smul (coeff B n)
    have hb : 0 ≤ coeff B n := by unfold coeff; positivity
    rw [show piece B n = coeff B n • (Real.smoothTransition ∘
      (fun y : ℝ => n + 1 - y)) from rfl, hg.fderiv, norm_smul, Real.norm_of_nonneg hb]
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, norm_neg]
    rw [mul_right_comm]
    exact mul_le_mul (major B n (hr h)) (ht _) (norm_nonneg _) (by positivity)
  have hz : piece B n =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (lt_of_not_ge h)] with x hx
    rw [piece, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le), mul_zero]
  rw [hz.fderiv_eq, fderiv_const_apply, norm_zero, zero_mul]
  positivity

theorem derivative (B : ℕ → ℝ) (t : ℝ) {R C : ℝ} (hp : 0 ≤ R)
    (hc : 0 ≤ C) (ht : ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ C)
    (hr : ∀ n : ℕ, t ≤ n + 1 → R ≤ 1 + |B n|) :
    ‖fderiv ℝ (taper B) t‖ * R ≤ 2 * C := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hd (i : ℕ) (_ : i ∈ Finset.range N) : DifferentiableAt ℝ (piece B i) t :=
    (piece_smooth B i).differentiable (by simp) _
  rw [(finite_germ B hN).fderiv_eq, fderiv_add_const, fderiv_fun_sum hd]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hp).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun n _ => piece_deriv B n t hc ht (hr n)).trans ?_
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  have h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ((summable_geometric_of_lt_one h₀ h₁).sum_le_tsum _ (fun _ _ => by positivity)).trans ?_
  rw [tsum_geometric_of_lt_one h₀ h₁]
  norm_num

end Width

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
