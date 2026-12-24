import Papers.WP.Proof.Local.MarkedSpatialTaylor

/-! From the path event to the Gaussian finite-dimensional test on
the original marked tree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

def normSum (b : J → ℝ) := ∑ j, |b j|

def sharedKernel (p : J → List ℕ) (j k : J) : ℝ :=
  shared (p j) (p k) * sigmaSq

theorem variance_nonneg (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0) (b : J → ℝ) (p : J → List ℕ) :
    0 ≤ quadratic b (fun j k => s.pathCov (p j) (p k)) / 2 := by
  rw [← variance_quadratic s b p hs]
  exact Finset.sum_nonneg fun _ _ => div_nonneg
    (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)

private theorem exp_shift (x y a : ℝ) (hx : 0 ≤ x) (h : |x - y| ≤ a) (ha : a ≤ 1) :
    ‖(Real.exp (-x) : ℂ) - (Real.exp (-y) : ℂ)‖ ≤ 2 * a := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show Real.exp (-x) - Real.exp (-y) = -Real.exp (-x) * (Real.exp (x - y) - 1) by
      rw [neg_mul,mul_sub,← Real.exp_add,show -x+(x - y) = -y by ring]
      ring,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (abs_nonneg _)).trans (by
      rw [one_mul]
      exact (Real.abs_exp_sub_one_le (h.trans ha)).trans (by gcongr))

def pairErr (b : J → ℝ) (a : ℝ) := normSum b ^ 2 * (2 * sigmaSq + 5 * a) / 2

theorem normal_shared (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0) (b : J → ℝ) (p : J → List ℕ)
    (hp : ∀ j, p j ∈ s.cylinder.rankPaths) (D : ℕ) (hd : ∀ j, (p j).length ≤ D)
    (a : ℝ) (hC : s.code ∉ covFailure D a) (ha : pairErr b a ≤ 1) :
    ‖s.mean (markedPathTest b p) [] -
      (Real.exp (-(quadratic b (sharedKernel p) / 2)) : ℂ)‖ ≤
      normSum b ^ 3 * (∑ j, s.pathMoment 2 (p j)) / 2 +
      normSum b ^ 4 * (∑ j, s.pathMoment 3 (p j)) / 4 + 2 * pairErr b a := by
  have hc (j k : J) :
      |s.pathCov (p j) (p k) - sharedKernel p j k| ≤ 2 * sigmaSq + 5 * a :=
    le_of_not_gt fun h => hC ⟨s,rfl,hs,p j,hp j,p k,hp k,hd j,hd k,h⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (linear_normal_error s hs b p)
      (exp_shift _ _ _ (variance_nonneg s hs b p) ?_ ha))
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (quadratic_difference b _ _ _ hc) (by norm_num)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
