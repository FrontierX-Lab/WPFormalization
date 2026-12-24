import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspShellBounds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspInverseScale

/-! A single integrable majorant for the squared antiholomorphic derivatives of all cusp cutoffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville.Puncture

open Boundary Plane

theorem shell_inverse_integrable {r : ℝ} (hr : r < 1) :
    IntegrableOn (fun z => (radialScale z)⁻¹) (closedBall (0 : ℂ) r) := by
  obtain ⟨s,hs,hi⟩ := inverse_scale
  have hc : Continuous radialScale := (Real.continuous_mul_log.comp continuous_norm).pow 2
  have ht : ContinuousOn (fun z => (radialScale z)⁻¹)
      (closedBall (0 : ℂ) r \ ball (0 : ℂ) s) := by
    intro z hz
    have hn : z ≠ 0 := by rintro rfl; exact hz.2 (mem_ball_self hs)
    have hl := Real.log_neg (norm_pos_iff.mpr hn)
      ((mem_closedBall_zero_iff.mp hz.1).trans_lt hr)
    have hu : radialScale z ≠ 0 := pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hn) hl.ne)
    exact (hc.continuousAt.inv₀ hu).continuousWithinAt
  have hj := ht.integrableOn_compact (μ := volume) ((isCompact_closedBall _ _).diff isOpen_ball)
  exact (hi.union hj).mono_set (by intro z hz; by_cases h : z ∈ ball (0 : ℂ) s <;> simp [h,hz])

theorem shell_dir_squared :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ z : ℂ, z ≠ 0 →
      ∀ b : ℂ, ‖b‖ = 1 → (dir b (annulus a) z) ^ 2 ≤ C * (radialScale z)⁻¹ := by
  have h₁ : ContDiff ℝ ∞ (deriv profile) := (profile_smooth.of_le (by simp)).deriv'
  obtain ⟨A,ha⟩ := profile_support.deriv.exists_bound_of_continuous h₁.continuous
  refine ⟨A ^ 2 * 4,by positivity,fun a h z hz b hb => ?_⟩
  by_cases hh : ‖logSquare z / a‖ < 1 ∨ 2 < ‖logSquare z / a‖
  · rw [(shell_flat hz hh).2 b,zero_pow (by decide : 2 ≠ 0),radialScale]
    positivity
  push Not at hh
  have he : dir b (annulus a) z = _ :=
    (congrArg (fun L : ℂ →L[ℝ] ℝ => L b) ((annulus_near a hz).fderiv_eq (𝕜 := ℝ))).trans
      (profile_dir profile_smooth hz a b)
  have hm := pow_le_pow_left₀ (norm_nonneg _) (ha (logSquare z / a)) 2
  rw [Real.norm_eq_abs,sq_abs] at hm
  rw [he,mul_pow,mul_assoc (A ^ 2)]
  exact mul_le_mul hm (shell_scale h hz hh.1 hh.2 hb) (sq_nonneg _) (sq_nonneg _)

local notation "Δ" => mirror ((1, Complex.I) : ℂ × ℂ)

theorem shell_dz_formula {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖dz Δ (asComplex (annulus a)) z‖ ^ 2 =
      ((dir 1 (annulus a) z) ^ 2 + (dir (-Complex.I) (annulus a) z) ^ 2) / 4 := by
  have h := (annulus_smooth ha).contDiffAt (x := z)
  rw [dz,mirror,rd_real h,rd_real h,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

theorem annulus_dz_majorant {r : ℝ} (hr : r < 1) :
    ∃ G : ℂ → ℝ, IntegrableOn G (closedBall 0 r) ∧
      ∀ n : ℕ, ∀ z : ℂ, z ≠ 0 → z ∈ closedBall 0 r →
      ‖dz Δ (asComplex (annulus ((n : ℝ) + 1))) z‖ ^ 2 ≤ G z := by
  obtain ⟨C,_,hc⟩ := shell_dir_squared
  refine ⟨_,(shell_inverse_integrable hr).const_mul (C / 2),fun n z hz _ => ?_⟩
  have hp : 0 < (n : ℝ) + 1 := by positivity
  rw [shell_dz_formula hp]
  linarith only [hc _ hp z hz 1 (norm_one (α := ℂ)),hc _ hp z hz (-Complex.I) (by simp)]

end Physical.Liouville.Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
