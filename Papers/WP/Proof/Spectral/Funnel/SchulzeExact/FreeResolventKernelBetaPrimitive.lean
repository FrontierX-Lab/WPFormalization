import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-! The radial Green equation reduces to the exact derivative of a
Beta-cell primitive that vanishes at both endpoints. -/

noncomputable section
set_option autoImplicit false

open Complex Set

namespace WP.V5.Spectral.SchulzeExact

/-- The exact integration-by-parts primitive for the explicit free
hyperbolic Green kernel. -/
def freeKernelBetaPrimitive (s : ℂ) (t x : ℝ) : ℂ :=
  (x : ℂ) ^ s * (1 - (x : ℂ)) ^ s * ((4 * x + t : ℝ) : ℂ) ^ (-s - 1)

theorem free_kernel_beta_primitive_boundary (s : ℂ) (hs : 0 < s.re) (t : ℝ) :
    freeKernelBetaPrimitive s t 0 = 0 ∧ freeKernelBetaPrimitive s t 1 = 0 := by
  have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
  simp [freeKernelBetaPrimitive, Complex.zero_cpow hs₀]

theorem continuousOn_freeKernelBetaPrimitive (s : ℂ) (hs : 0 < s.re) (t : ℝ) (ht : 0 < t) :
    ContinuousOn (freeKernelBetaPrimitive s t) (Icc 0 1) := by
  intro x hx
  have hX : 0 ≤ ((x : ℝ) : ℂ).re := hx.1
  have hY : 0 ≤ (1 - (x : ℂ)).re := by simpa only [sub_re,one_re,ofReal_re] using sub_nonneg.mpr hx.2
  have hT : ((4 * x + t : ℝ) : ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (by linarith [hx.1])
  have hC : ContinuousAt (fun y : ℝ => (y : ℂ)) x := Complex.continuous_ofReal.continuousAt
  have hR : ContinuousAt (fun y : ℝ => ((4 * y + t : ℝ) : ℂ)) x :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add continuous_const)).continuousAt
  have hYC : ContinuousAt (fun y : ℝ => 1 - (y : ℂ)) x := continuousAt_const.sub hC
  have h₁ : ContinuousAt (fun y : ℝ => (y : ℂ) ^ s) x :=
    (continuousAt_cpow_const_of_re_pos (Or.inl hX) hs).comp hC
  have hCY : ContinuousAt (fun y : ℂ => y ^ s) (1 - (x : ℂ)) :=
    continuousAt_cpow_const_of_re_pos (Or.inl hY) hs
  have h₂ : ContinuousAt (fun y : ℝ => (1 - (y : ℂ)) ^ s) x :=
    hCY.comp (f := fun y : ℝ => 1 - (y : ℂ)) hYC
  exact ((h₁.mul h₂).mul (hR.cpow continuousAt_const hT)).continuousWithinAt

private theorem cpow_strip_one {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    z ^ w = z ^ (w - 1) * z := by
  calc
    z ^ w = z ^ (w - 1 + 1) := by rw [sub_add_cancel]
    _ = z ^ (w - 1) * z := by rw [Complex.cpow_add _ _ hz, Complex.cpow_one]

/-- Differentiating the Beta primitive supplies the exact polynomial
coefficient of the radial differential expression. -/
theorem hasDerivAt_freeKernelBetaPrimitive (s : ℂ) (hs : 0 < s.re)
    (t x : ℝ) (ht : 0 < t) (hx : x ∈ Ioo 0 1) :
    let v := ((4 * x + t : ℝ) : ℂ)
    HasDerivAt (freeKernelBetaPrimitive s t)
      ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (s - 1) * v ^ (-s - 1 - 1) *
        (s * (1 - 2 * (x : ℂ)) * v - 4 * (s + 1) * (x : ℂ) * (1 - (x : ℂ)))) x := by
  let v := ((4 * x + t : ℝ) : ℂ)
  have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
  have hn : -s - 1 ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [sub_re,neg_re,one_re,zero_re] at hRe
    linarith
  have hX : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hY : 1 - (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
  have hVreal : 0 < 4 * x + t := by linarith only [ht,hx.1]
  have hV : v ≠ 0 := Complex.ofReal_ne_zero.mpr hVreal.ne'
  have hD₁ := hasDerivAt_ofReal_cpow_const hx.1.ne' hs₀
  have hLin₂ : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa only [id_eq] using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hD₂ :
      HasDerivAt (fun y : ℝ => (1 - (y : ℂ)) ^ s) (-(s * (1 - (x : ℂ)) ^ (s - 1))) x := by
    have h := (hasDerivAt_ofReal_cpow_const (sub_pos.mpr hx.2).ne' hs₀).scomp x hLin₂
    simpa only [Function.comp_def,Complex.ofReal_sub,Complex.ofReal_one,neg_smul,one_smul] using h
  have hLin₃ : HasDerivAt (fun y : ℝ => 4 * y + t) 4 x := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul (4 : ℝ)).add_const t
  have hD₃ : HasDerivAt (fun y : ℝ => ((4 * y + t : ℝ) : ℂ) ^ (-s - 1))
      ((4 : ℂ) * ((-s - 1) * v ^ (-s - 1 - 1))) x := by
    have h := (hasDerivAt_ofReal_cpow_const hVreal.ne' hn).scomp x hLin₃
    simpa only [Function.comp_def,Complex.real_smul,Complex.ofReal_ofNat,v] using h
  convert ((hD₁.mul hD₂).mul hD₃) using 1
  · rfl
  · simp only [Pi.mul_apply]
    rw [cpow_strip_one hX s,cpow_strip_one hY s,cpow_strip_one hV (-s - 1)]
    dsimp only [v]
    ring

/-- The normalized radial polynomial is exactly four times the
Beta-primitive's coefficient, with sign appropriate to the free
hyperbolic resolvent. -/
theorem free_kernel_radial_beta_polynomial (s t x : ℂ) :
    (s + 1) * t * (t + 4) - (2 * t + 4) * (4 * x + t) -
      (s - 1) * (4 * x + t) ^ 2 =
        4 * (s * (1 - 2 * x) * (4 * x + t) - 4 * (s + 1) * x * (1 - x)) := by
  ring

end WP.V5.Spectral.SchulzeExact
