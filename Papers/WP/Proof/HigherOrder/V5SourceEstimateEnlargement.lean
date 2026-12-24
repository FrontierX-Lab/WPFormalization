import Mathlib

noncomputable section
namespace WP.HigherOrder.V5

lemma source_mul_exp_enlarge (A B u v : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) (huv : u ≤ v) :
    A*Real.exp u ≤ B*Real.exp v :=
  mul_le_mul hAB (Real.exp_le_exp.mpr huv) (Real.exp_pos _).le (hA.trans hAB)

lemma source_exp_weight_enlarge (C0 C b a h W : ℝ) (hC0 : 0 ≤ C0) (hC : C0 ≤ C)
    (hW : 0 ≤ W) (hba : a ≤ b) (hh : 0 ≤ h) :
    C0*W*Real.exp (-b*h) ≤ C*W*Real.exp (-a*h) := by
  apply source_mul_exp_enlarge _ _ _ _ (mul_nonneg hC0 hW) (mul_le_mul_of_nonneg_right hC hW)
  nlinarith [mul_le_mul_of_nonneg_right hba hh]

lemma source_quadratic_growth_enlarge (C0 D C u : ℝ) (hC0 : 0 ≤ C0) (hC : C0 ≤ C) (hD : D ≤ C) (hu : 0 ≤ u) :
    C0*Real.exp (D*u^2+D*u) ≤ C*Real.exp (C*u^2+C*u) := by
  apply source_mul_exp_enlarge _ _ _ _ hC0 hC
  exact add_le_add (mul_le_mul_of_nonneg_right hD (sq_nonneg _)) (mul_le_mul_of_nonneg_right hD hu)

end WP.HigherOrder.V5
