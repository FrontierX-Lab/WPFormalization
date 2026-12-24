import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRise

/-! Uniform scaling of every derivative on the shrinking annulus. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Drop.MeasuredCut

open Physical Weak Physical.Boundary

theorem order_rise_scale (k : ℕ) (s x : ℝ) :
    iteratedDeriv k (rise s) x = iteratedDeriv k (rise 1) (x / s) * (1 / s) ^ k := by
  induction k generalizing x with
  | zero => simp [rise]
  | succ k ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,funext ih]
    have hh := ((((order_rise_smooth 1 k).differentiable one_ne_zero) (x / s)).hasDerivAt.comp x
      ((hasDerivAt_id' x).div_const s)).mul_const ((1 / s) ^ k)
    simp only [Function.comp_apply] at hh
    rw [hh.deriv,pow_succ]
    ring

theorem order_rise_cost (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s m : ℝ), 0 < s → m ∈ Set.Ioo (s / 2) (3 * s) →
      ‖iteratedDeriv k (rise s) m‖ * m ^ k ≤ A := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (order_rise_smooth 1 k).continuous.continuousOn
  refine ⟨|C| * 3 ^ k,by positivity,?_⟩
  intro s m hs hm
  have hu : m / s ∈ Set.Icc (0 : ℝ) 3 :=
    ⟨div_nonneg ((half_pos hs).trans hm.1).le hs.le,(div_le_iff₀ hs).mpr hm.2.le⟩
  rw [order_rise_scale k s m,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (1 / s) ^ k),
    mul_assoc,← mul_pow,one_div,inv_mul_eq_div]
  exact mul_le_mul ((hC (m / s) hu).trans (le_abs_self _)) (pow_le_pow_left₀ hu.1 hu.2 k)
    (pow_nonneg hu.1 _) (abs_nonneg _)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
