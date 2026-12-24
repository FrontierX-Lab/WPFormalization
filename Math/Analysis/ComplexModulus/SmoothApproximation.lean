module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Smooth pointwise approximations of complex modulus with the same
nonexpansion bound on first derivatives. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis

def smoothModulus (ε : ℝ) (z : ℂ) : ℝ := Real.sqrt (Complex.normSq z + ε ^ 2) - ε

theorem smoothModulus_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℂ) : 0 ≤ smoothModulus ε z := by
  unfold smoothModulus
  have hS : ε ≤ Real.sqrt (Complex.normSq z + ε ^ 2) := calc
    ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (Complex.normSq_nonneg z))
  exact sub_nonneg.mpr hS

theorem smoothModulus_le_norm {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    smoothModulus ε z ≤ ‖z‖ := by
  unfold smoothModulus
  have hN := Complex.norm_nonneg z
  have hR : Real.sqrt (Complex.normSq z + ε ^ 2) ≤ ‖z‖ + ε := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg hN hε.le, ?_⟩
    rw [← Complex.sq_norm]
    nlinarith only [mul_nonneg hN hε.le]
  linarith

private theorem norm_le_regularizedSqrt (ε : ℝ) (z : ℂ) :
    ‖z‖ ≤ Real.sqrt (Complex.normSq z + ε ^ 2) := calc
  ‖z‖ = Real.sqrt (Complex.normSq z) := by rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg z)]
  _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

theorem norm_sub_smoothModulus_le {ε : ℝ} (z : ℂ) :
    ‖z‖ - smoothModulus ε z ≤ ε := by
  unfold smoothModulus
  linarith only [norm_le_regularizedSqrt ε z]

@[simp] theorem smoothModulus_zero {ε : ℝ} (hε : 0 < ε) : smoothModulus ε 0 = 0 := by
  simp [smoothModulus, Real.sqrt_sq hε.le]

private theorem contDiff_normSq (n : ℕ∞) : ContDiff ℝ n Complex.normSq := by
  have hr : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  convert (hr.mul hr).add (hi.mul hi) using 1
  funext z
  simp [Complex.normSq_apply]

theorem contDiff_smoothModulus {ε : ℝ} (hε : 0 < ε) (n : ℕ∞) :
    ContDiff ℝ n (smoothModulus ε) := by
  have hSq : ContDiff ℝ n (fun z : ℂ => Complex.normSq z + ε ^ 2) :=
    (contDiff_normSq n).add contDiff_const
  exact (hSq.sqrt (fun z => (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z)
    (pow_pos hε _)).ne')).sub contDiff_const

private theorem fderiv_normSq_apply (z v : ℂ) :
    fderiv ℝ Complex.normSq z v = 2 * ((starRingEnd ℂ z) * v).re := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have h := (hr.mul hr).add (hi.mul hi)
  have hEq : (⇑Complex.reCLM * ⇑Complex.reCLM + ⇑Complex.imCLM * ⇑Complex.imCLM) =
      (Complex.normSq : ℂ → ℝ) := by
    funext w
    simp [Complex.normSq_apply, Pi.add_apply, Pi.mul_apply]
  rw [hEq] at h
  rw [h.fderiv]
  simp [Complex.mul_re]; ring

theorem norm_fderiv_smoothModulus_apply_le {ε : ℝ} (hε : 0 < ε) (z v : ℂ) :
    ‖fderiv ℝ (smoothModulus ε) z v‖ ≤ ‖v‖ := by
  have hP : 0 < Complex.normSq z + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (pow_pos hε _)
  have hs := (Real.hasDerivAt_sqrt hP.ne').comp_hasFDerivAt z
    (((contDiff_normSq 1).differentiable (by norm_num) z).hasFDerivAt.add_const (ε ^ 2))
  have hd := hs.sub_const ε
  change HasFDerivAt (smoothModulus ε) _ z at hd
  rw [hd.fderiv]
  have hFormula : (1 / (2 * Real.sqrt (Complex.normSq z + ε ^ 2))) *
      (2 * ((starRingEnd ℂ z) * v).re) =
      ((starRingEnd ℂ z) * v).re / Real.sqrt (Complex.normSq z + ε ^ 2) := by ring
  simp only [smul_apply, smul_eq_mul, fderiv_normSq_apply]
  rw [hFormula, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hP)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hP)).mpr
  calc
    _ ≤ ‖(starRingEnd ℂ z) * v‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖v‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖v‖ * Real.sqrt (Complex.normSq z + ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (norm_le_regularizedSqrt ε z) (norm_nonneg v)).trans_eq
        (mul_comm _ _)

end WP.Analysis
