import Mathlib

noncomputable section
namespace WP.Analysis.V5

lemma local_comparison_arbitrary_order_rate (A E D Dreal h : ℝ) (K : ℕ)
    (hA : 0 < A) (hDr : 0 ≤ Dreal) (hh : 1 ≤ h) :
    4*Real.sqrt (Dreal/h^(K+1))*(D*Real.exp (E*(16*Real.sqrt (A*Real.log h))^2)) =
      (4*Real.sqrt Dreal*D)*Real.rpow h (-((K:ℝ)+1)/2+(256*E)*A) := by
  have hp : 0 < h := by linarith
  have hAl : 0 ≤ A*Real.log h := mul_nonneg hA.le (Real.log_nonneg hh)
  have hs : Real.sqrt (h^(K+1)) = h^(((K:ℝ)+1)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast h (K+1),←Real.rpow_mul hp.le]
    congr 1
    push_cast
    ring
  have he : E*(16*Real.sqrt (A*Real.log h))^2 = Real.log h*((256*E)*A) := by
    rw [mul_pow,Real.sq_sqrt hAl]
    ring
  rw [Real.sqrt_div hDr,hs,he]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp]
  rw [show Real.log h*(-((K:ℝ)+1)/2+(256*E)*A) =
    Real.log h*((256*E)*A)-Real.log h*(((K:ℝ)+1)/2) by ring,Real.exp_sub]
  ring

end WP.Analysis.V5
