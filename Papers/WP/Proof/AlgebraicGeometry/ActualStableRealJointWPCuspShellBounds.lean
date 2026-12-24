import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShellScale

/-! Uniform control of radial cutoff derivatives by the reciprocal cusp scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}

theorem shell_flat {a : ℝ} (hz : z ≠ 0)
    (h : ‖logSquare z / a‖ < 1 ∨ 2 < ‖logSquare z / a‖) :
    dd (annulus a) z = 0 ∧ ∀ b, dir b (annulus a) z = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, annulus a =ᶠ[𝓝 z] fun _ => c := by
    have ht := ((log_square_smooth hz).continuousAt.div_const a)
    rcases h with h | h
    · exact ⟨1, (annulus_near a hz).trans (ht.eventually (profile_one h))⟩
    exact ⟨0, (annulus_near a hz).trans (ht.eventually (profile_zero h))⟩
  constructor
  · rw [dd, Relative.congr _ hc]
    unfold hessian dir
    simp
  intro b
  simp [dir, hc.fderiv_eq (𝕜 := ℝ)]

theorem shell_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ z, z ≠ (0 : ℂ) →
    ‖dd (annulus a) z‖ ≤ C * cost z ∧
      ∀ b : ℂ, ‖b‖ = 1 → ‖dir b (annulus a) z‖ ≤ C * cost z := by
  have h₁ : ContDiff ℝ ∞ (deriv profile) := (profile_smooth.of_le (by simp)).deriv'
  have h₂ : ContDiff ℝ ∞ (deriv (deriv profile)) := (h₁.of_le (by simp)).deriv'
  obtain ⟨A, ha⟩ := profile_support.deriv.exists_bound_of_continuous h₁.continuous
  obtain ⟨B, hb⟩ := profile_support.deriv.deriv.exists_bound_of_continuous h₂.continuous
  have hA := (norm_nonneg _).trans (ha 0)
  have hB := (norm_nonneg _).trans (hb 0)
  let C := max (‖-(4 * π)⁻¹‖ * (B * 8)) (A * 4)
  have hc : 0 ≤ C := (mul_nonneg hA (by norm_num : (0 : ℝ) ≤ 4)).trans (le_max_right _ _)
  refine ⟨C, hc, fun a h z hz => ?_⟩
  have hp := zero_le_one.trans (cost_ge z)
  by_cases hh : ‖logSquare z / a‖ < 1 ∨ 2 < ‖logSquare z / a‖
  · obtain ⟨hd, hd'⟩ := shell_flat hz hh
    exact ⟨by rw [hd, norm_zero]; exact mul_nonneg hc hp,
      fun b _ => by rw [hd', norm_zero]; exact mul_nonneg hc hp⟩
  push Not at hh
  have hk {b : ℂ} (hb : ‖b‖ = 1) := shell_scale h hz hh.1 hh.2 hb
  constructor
  · rw [annulus_dd a hz, norm_mul, norm_mul, Real.norm_of_nonneg
      (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    rw [mul_assoc, mul_assoc B]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul (hb _) _ (by positivity) hB
    unfold cost
    linarith [hk (norm_one (α := ℂ)), hk Complex.norm_I]
  intro b ht
  have he : dir b (annulus a) z = _ :=
    (congrArg (fun L : ℂ →L[ℝ] ℝ => L b) ((annulus_near a hz).fderiv_eq (𝕜 := ℝ))).trans
      (profile_dir profile_smooth hz a b)
  rw [he, norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  rw [mul_assoc]
  apply mul_le_mul (ha _) _ (norm_nonneg _) hA
  rw [Real.norm_eq_abs]
  have h' := hk ht
  unfold cost
  nlinarith [sq_nonneg (|dir b logSquare z / a| - 1), sq_abs (dir b logSquare z / a)]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
