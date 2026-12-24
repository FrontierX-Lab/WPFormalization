import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The original Cauchy response summed over the half-integer scale lattice. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure

/-- The real Fourier response of one symmetric difference of the Cauchy law. -/
def cauchyScaleResponse (s d u : ℝ) : ℝ :=
  Real.exp (-(s-d)*u) + Real.exp (-(s+d)*u) - 2*Real.exp (-s*u)

private theorem response_geometric (j : ℕ) (d u : ℝ) :
    cauchyScaleResponse ((j:ℝ)+1/2) d u =
      (Real.exp (-u))^j * (Real.exp (-u/2) * (Real.exp (d*u) + Real.exp (-d*u) - 2)) := by
  unfold cauchyScaleResponse
  rw [← Real.exp_nat_mul]
  rw [show -((j:ℝ)+1/2-d)*u = (j:ℝ)*(-u) + (-u/2 + d*u) by ring,
    show -((j:ℝ)+1/2+d)*u = (j:ℝ)*(-u) + (-u/2 + (-d*u)) by ring,
    show -((j:ℝ)+1/2)*u = (j:ℝ)*(-u) + (-u/2) by ring]
  simp only [Real.exp_add, neg_mul]
  ring

/-- The series used in Huang (5.10) is genuinely convergent on the positive half-line. -/
theorem cauchy_scale_response_summable (d u : ℝ) (hu : 0 < u) :
    Summable (fun j : ℕ => cauchyScaleResponse ((j:ℝ)+1/2) d u) := by
  simp_rw [response_geometric]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))).mul_right _

/-- Original reciprocal-hyperbolic-sine series (5.10), before the 1/k weight. -/
theorem cauchy_scale_response_sum (d u : ℝ) (hu : 0 < u) :
    (∑' j : ℕ, cauchyScaleResponse ((j:ℝ)+1/2) d u) =
      2 * Real.sinh (d*u/2)^2 / Real.sinh (u/2) := by
  simp_rw [response_geometric]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))]
  have hA (v : ℝ) : Real.exp v + Real.exp (-v) - 2 = 4 * Real.sinh (v/2)^2 := by
    rw [Real.sinh_eq]
    have hp := Real.exp_add (v/2) (v/2)
    have hm := Real.exp_add (-(v/2)) (-(v/2))
    have hzero := Real.exp_add (v/2) (-(v/2))
    rw [show v/2+v/2 = v by ring] at hp
    rw [show -(v/2)+-(v/2) = -v by ring] at hm
    rw [add_neg_cancel, Real.exp_zero] at hzero
    linear_combination hp + hm - 2*hzero
  have hB : Real.exp (-u/2) * (2 * Real.sinh (u/2)) = 1 - Real.exp (-u) := by
    rw [Real.sinh_eq]
    have hzero := Real.exp_add (-u/2) (u/2)
    have hm := Real.exp_add (-u/2) (-(u/2))
    rw [show -u/2+u/2 = 0 by ring, Real.exp_zero] at hzero
    rw [show -u/2 + -(u/2) = -u by ring] at hm
    rw [show -(u/2) = -u/2 by ring] at hm ⊢
    linear_combination -hzero + hm
  have hn : -(d*u) = -d*u := by ring
  rw [← hn, hA (d*u), ← hB]
  have hS : Real.sinh (u/2) ≠ 0 := by
    have hExp : Real.exp (-(u/2)) < Real.exp (u/2) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.sinh_eq]
    exact (div_pos (sub_pos.mpr hExp) (by norm_num)).ne'
  field_simp [hS, (Real.exp_pos _).ne']
  ring

end WP.V5.Spectral.LeadingMeasure
