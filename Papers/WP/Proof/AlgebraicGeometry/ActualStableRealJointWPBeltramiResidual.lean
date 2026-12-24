import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDoubled

/-! A normalized residual and its derivatives off the circle. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {H : ℂ → ℂ} {u : ↥𝔻₀ ≃ₜ ↥𝔻₀}
    (hu : ∀ z : ↥𝔻₀, H z.val = (u z).val) (h₀ : H 0 = 0)

def scale (H : ℂ → ℂ) : ℂ := conj (deriv H 0)

def residual (H : ℂ → ℂ) (z : ℂ) : ℂ := scale H * double H z - z

theorem residual_derivative {z : ℂ} (hd : DifferentiableAt ℝ (double H) z) :
    dz (residual H) z = scale H * dz (double H) z - 2 ∧
    dbar (residual H) z = scale H * dbar (double H) z := by
  have hg : fderiv ℝ (residual H) z =
      scale H • fderiv ℝ (double H) z - ContinuousLinearMap.id ℝ ℂ := by
    unfold residual
    rw [fderiv_fun_sub (g := fun y => y) (hd.const_mul (scale H)) differentiableAt_id,
      fderiv_const_mul hd, fderiv_fun_id]
  simp only [dz, dbar, hg, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  constructor
  · linear_combination I_sq
  · linear_combination -I_sq

include hu h₀ in
theorem residual_smooth (h : ∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 H z)
    (z : ℂ) (hz : ‖z‖ ≠ 1) : ContDiffAt ℝ 1 (residual H) z :=
  (contDiffAt_const.mul (double_smooth hu h₀ h z hz)).sub contDiffAt_id

theorem residual_bound {C R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (hb : ‖double H z‖ ≤ C) :
    ‖residual H z‖ ≤ ‖scale H‖ * C + R := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ hz)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

include hu h₀ in
theorem residual_matches : Matches (residual H) := by
  obtain ⟨⟨C, hC⟩, h⟩ := double_matches hu h₀
  constructor
  · refine ⟨‖scale H‖ * C + 2, ?_⟩
    filter_upwards [hC, collar] with r hc hr
    intro θ
    exact ⟨residual_bound (by rw [ray_norm, abs_of_pos hr.1]; exact (hr.2.1.trans one_lt_two).le)
      (hc θ).1, residual_bound (by rw [ray_norm, abs_of_pos (inv_pos.mpr hr.1)]
                                   exact hr.2.2.2.le) (hc θ).2⟩
  intro θ
  have a : Tendsto (fun r : ℝ => ray r θ) (𝓝[<] 1) (𝓝 (ray 1 θ)) :=
    continuousWithinAt_id.tendsto.smul_const (unit θ)
  have b : Tendsto (fun r : ℝ => ray r⁻¹ θ) (𝓝[<] 1) (𝓝 (ray 1 θ)) :=
    towards_one.smul_const (unit θ)
  have ht := ((h θ).const_mul (scale H)).sub (a.sub b)
  rw [mul_zero, sub_self, sub_zero] at ht
  exact ht.congr (fun _ => by unfold residual; ring)

end WP.Analysis.PlanarRegularity.Beltrami
