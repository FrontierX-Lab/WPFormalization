import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFNPull

/-! A smooth approximation to the cutoff with the exact inner affine intercept. -/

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

def ramp (s : ℝ) : ℝ := s * Real.smoothTransition s

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul Real.smoothTransition.contDiff

theorem ramp_left {s : ℝ} (h : s ≤ 0) : ramp s = 0 ∧ deriv ramp s = 0 := by
  have hr : HasDerivAt ramp (1 * Real.smoothTransition s + s * deriv Real.smoothTransition s) s :=
    (hasDerivAt_id' s).mul
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
  refine ⟨by rw [ramp, Real.smoothTransition.zero_of_nonpos h, mul_zero], ?_⟩
  rcases h.eq_or_lt with e | h'
  · rw [hr.deriv, Real.smoothTransition.zero_of_nonpos h, e, zero_mul, mul_zero, zero_add]
  have he : ramp =ᶠ[𝓝 s] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds h'] with x hx
    rw [ramp, Real.smoothTransition.zero_of_nonpos (le_of_lt hx), mul_zero]
  rw [he.deriv_eq, deriv_const]

theorem ramp_right {s : ℝ} (h : 1 < s) : ramp s = s ∧ deriv ramp s = 1 := by
  have he : ramp =ᶠ[𝓝 s] id := by
    filter_upwards [lt_mem_nhds h] with x hx
    rw [ramp, Real.smoothTransition.one_of_one_le (le_of_lt hx), mul_one, id_eq]
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (hasDerivAt_id s).deriv⟩

def correction (a δ t : ℝ) := δ * ramp ((a - t) / δ)
def factor (a δ t : ℝ) := 1 - deriv ramp ((a - t) / δ)

theorem correction_smooth (a δ : ℝ) : ContDiff ℝ ∞ (correction a δ) :=
  contDiff_const.mul (ramp_smooth.comp ((contDiff_const.sub contDiff_id).div_const δ))

theorem correction_deriv {δ : ℝ} (hδ : 0 < δ) (a t : ℝ) :
    HasDerivAt (correction a δ) (factor a δ t - 1) t := by
  have hr := (ramp_smooth.differentiable (by simp) ((a - t) / δ)).hasDerivAt
  have hs := (((hasDerivAt_id' t).const_sub a).div_const δ)
  have he : factor a δ t - 1 = δ * (deriv ramp ((a - t) / δ) * (-1 / δ)) := by
    unfold factor
    field_simp
    ring
  rw [he]
  exact (hr.comp t hs).const_mul δ

theorem correction_exact {a δ t : ℝ} (hδ : 0 < δ) (h : t + δ < a) :
    correction a δ t = a - t ∧ factor a δ t = 0 := by
  have h' : 1 < (a - t) / δ := (one_lt_div hδ).mpr (by linarith)
  rw [correction, (ramp_right h').1, mul_div_cancel₀ _ hδ.ne', factor, (ramp_right h').2,
    sub_self]
  exact ⟨rfl, rfl⟩

theorem correction_zero {a δ t : ℝ} (hδ : 0 < δ) (h : a ≤ t) :
    correction a δ t = 0 ∧ factor a δ t = 1 := by
  have h' := ramp_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le)
  rw [correction, h'.1, mul_zero, factor, h'.2, sub_zero]
  exact ⟨rfl, rfl⟩

theorem factor_continuous (a δ : ℝ) : Continuous (factor a δ) :=
  continuous_const.sub ((ramp_smooth.continuous_deriv (by simp)).comp
    ((continuous_const.sub continuous_id).div_const δ))

theorem factor_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ a δ t, ‖factor a δ t‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_const (y := (1 : ℝ))).sub (ramp_smooth.continuous_deriv
      (by simp))).continuousOn
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro a δ t
  unfold factor
  rcases le_or_gt ((a - t) / δ) 0 with h | h
  · rw [(ramp_left h).2, sub_zero, norm_one]
    exact le_max_left _ _
  rcases le_or_gt ((a - t) / δ) 1 with l | l
  · exact (hB _ ⟨h.le, l⟩).trans (le_max_right _ _)
  rw [(ramp_right l).2, sub_self, norm_zero]
  exact zero_le_one.trans (le_max_left _ _)

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
