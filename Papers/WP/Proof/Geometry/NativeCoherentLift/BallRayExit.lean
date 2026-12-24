import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-! The far intersection of a positive ray with a circular disk, computed
from its original Euclidean coordinates. -/

noncomputable section
set_option autoImplicit false
open Set Metric

namespace WP.V5.Stage1.CoherentLift

private def rayDot (p u : ℂ) : ℝ := p.re * u.re + p.im * u.im

/-- The far circular parameter on the given unit ray. -/
def circularRayExit (ρ : ℝ) (p u : ℂ) : ℝ :=
  -rayDot p u + Real.sqrt ((rayDot p u)^2 + ρ^2 - ‖p‖^2)

private theorem expansion_ray_normSq (p u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    ‖p + s • u‖ ^ 2 = ‖p‖^2 + 2 * s * rayDot p u + s^2 := by
  have h := Complex.normSq_eq_norm_sq u
  rw [hu] at h
  simp only [Complex.normSq_apply] at h
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, rayDot]
  linear_combination s^2 * h

theorem continuous_circularRayExit (ρ : ℝ) (p : ℂ) : Continuous (circularRayExit ρ p) := by
  have hdot : Continuous (rayDot p) :=
    (continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)
  exact hdot.neg.add (((hdot.pow 2).add continuous_const).sub continuous_const).sqrt

/-- If the actual point at parameter `s` lies inside the disk, the computed
parameter is at least `s` and its image lies on the circle. -/
theorem circularRayExit_ge_and_mem_sphere {ρ : ℝ} (hρ : 0 ≤ ρ) (p u : ℂ) (hu : ‖u‖ = 1)
    (s : ℝ) (hx : p + s • u ∈ closedBall (0 : ℂ) ρ) :
    s ≤ circularRayExit ρ p u ∧ p + circularRayExit ρ p u • u ∈ sphere (0 : ℂ) ρ := by
  have hx' : ‖p + s • u‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hxSq := (sq_le_sq₀ (norm_nonneg _) hρ).mpr hx'
  rw [expansion_ray_normSq p u hu] at hxSq
  let D := (rayDot p u) ^ 2 + ρ ^ 2 - ‖p‖ ^ 2
  have hSq : (s + rayDot p u) ^ 2 ≤ D := by dsimp [D]; nlinarith only [hxSq]
  have hD : 0 ≤ D := (sq_nonneg _).trans hSq
  have hAbs : |s + rayDot p u| ≤ Real.sqrt D := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg D)).mp
    rw [sq_abs, Real.sq_sqrt hD]
    exact hSq
  constructor
  · change s ≤ -rayDot p u + Real.sqrt D
    linarith only [(le_abs_self (s + rayDot p u)).trans hAbs]
  · rw [mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) hρ).mp
    rw [expansion_ray_normSq p u hu]
    have hDecomp : (circularRayExit ρ p u + rayDot p u) ^ 2 = D := by
      have he : circularRayExit ρ p u + rayDot p u = Real.sqrt D := by
        unfold circularRayExit D
        ring
      rw [he, Real.sq_sqrt hD]
    dsimp [D] at hDecomp
    nlinarith only [hDecomp]

theorem le_circularRayExit_of_mem_closedBall {ρ : ℝ} (hρ : 0 ≤ ρ) (p u : ℂ) (hu : ‖u‖ = 1)
    (s : ℝ) (hx : p + s • u ∈ closedBall (0 : ℂ) ρ) : s ≤ circularRayExit ρ p u :=
  (circularRayExit_ge_and_mem_sphere hρ p u hu s hx).1

#print axioms circularRayExit_ge_and_mem_sphere

end WP.V5.Stage1.CoherentLift
