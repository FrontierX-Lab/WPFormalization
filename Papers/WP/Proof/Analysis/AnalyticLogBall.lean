import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A normalized holomorphic logarithm on a disk

A nonvanishing holomorphic function on a disk has a holomorphic logarithm
normalized to vanish at the center. The proof integrates the logarithmic
derivative and shows that `exp(-h) * g` is constant on the disk.
-/

noncomputable section
namespace WP.Analysis
open Complex Metric Set

/-- A nonvanishing holomorphic function on a positive-radius disk centered at
zero admits a holomorphic logarithm of `g / g(0)`, normalized by `h(0) = 0`. -/
theorem exists_normalized_analytic_log_ball (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R))
    (hne : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball (0 : ℂ) R) ∧ h 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) R, Complex.exp (h z) = g z / g 0 := by
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have hquot : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball (0 : ℂ) R) :=
    (hg.deriv isOpen_ball).div hg hne
  obtain ⟨h, hh0, hh⟩ := hquot.isExactOn_ball.with_val_at 0 0
  let F (z : ℂ) := Complex.exp (-h z) * g z
  have hF : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt F 0 z := by
    intro z hz
    have hg' := hg.hasDerivAt (isOpen_ball.mem_nhds hz)
    have hden := hne z hz
    convert ((hh z hz).neg.cexp).mul hg' using 1
    field_simp
    ring
  have hFd : DifferentiableOn ℂ F (ball (0 : ℂ) R) :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  refine ⟨h, (fun z hz => (hh z hz).differentiableAt.differentiableWithinAt), hh0, ?_⟩
  intro z hz
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected hFd
    (fun z hz => (hF z hz).deriv) hz hzero
  have hEq : Complex.exp (-h z) * g z = g 0 := by
    simpa only [F, hh0, neg_zero, Complex.exp_zero, one_mul] using hconst
  apply (eq_div_iff (hne 0 hzero)).2
  calc
    Complex.exp (h z) * g 0 = Complex.exp (h z) * (Complex.exp (-h z) * g z) := by rw [hEq]
    _ = g z := by
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end WP.Analysis
