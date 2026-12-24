import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspRatioGradient

/-! Uniform annular derivative estimates with an integrable cusp majorant. -/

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


theorem shell_energy : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ z, z ≠ (0 : ℂ) →
    ∀ b : ℂ, ‖b‖ = 1 → (dir b (annulus a) z)^2 ≤ C * cost z := by
  have h₁ : ContDiff ℝ ∞ (deriv profile) := (profile_smooth.of_le (by simp)).deriv'
  obtain ⟨A, ha⟩ := profile_support.deriv.exists_bound_of_continuous h₁.continuous
  refine ⟨A^2 * 4, by positivity, ?_⟩
  intro a h z hz b hb
  have hp := zero_le_one.trans (cost_ge z)
  by_cases hh : ‖logSquare z / a‖ < 1 ∨ 2 < ‖logSquare z / a‖
  · rw [(shell_flat hz hh).2 b, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) hp
  push Not at hh
  have he : dir b (annulus a) z = _ :=
    (congrArg (fun L : ℂ →L[ℝ] ℝ => L b) ((annulus_near a hz).fderiv_eq (𝕜 := ℝ))).trans
      (profile_dir profile_smooth hz a b)
  rw [he, mul_pow, mul_assoc]
  have hA (x : ℝ) : (deriv profile x)^2 ≤ A^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (ha x) 2
  refine mul_le_mul (hA _) ?_ (sq_nonneg _) (sq_nonneg _)
  exact (shell_scale h hz hh.1 hh.2 hb).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))

theorem control_integrable (hr : 0 < r) (hc : CompleteDisk r f) :
    ∃ t > 0, IntegrableOn (fun z => cost z * logControl f z) (ball (0 : ℂ) t) := by
  obtain ⟨s, hs, _, hi⟩ := joint_integrable hr hc
  refine dominated_mass (g := fun z => 4 * (logControl f * areaControl f) z)
    ⟨s, hs, (hi.mono_set ball_subset_closedBall).const_mul 4⟩ ?_
  filter_upwards [scale_comparison hc.1, closedBall_mem_nhds (0 : ℂ) hr] with z hz ht hn
  have hh := (hc.2 z ht hn).1.continuousAt
  have hs' : Continuous radialScale := (Real.continuous_mul_log.comp continuous_norm).pow 2
  have hl : ContinuousAt (logControl f) z :=
    continuousAt_const.add (hh.neg.sub (continuousAt_const.mul
      (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hn)))).norm
  refine ⟨(continuousAt_const.add (hs'.continuousAt.inv₀ (hz hn).1.ne')).mul hl, ?_⟩
  have hl' : 0 ≤ logControl f z := by unfold logControl; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (cost_ge z)) hl'), Pi.mul_apply,
    mul_comm (logControl _ _), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hl'
  unfold cost areaControl
  linarith [(hz hn).2.2]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
