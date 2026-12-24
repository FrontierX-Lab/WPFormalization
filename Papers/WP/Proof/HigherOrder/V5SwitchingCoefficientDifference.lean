import Mathlib
import Math.Analysis.FiniteWatson

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5

/-- Finite-order uniqueness estimate before passing to the actual cusp lattice
limit. Its only coefficient premise is equality at strictly lower orders. -/
lemma switching_coefficient_difference (f : ℂ) (A B : ℕ → ℂ) (j : ℕ)
    (h a F E : ℝ) (hh : 0 < h) (ha : 0 < a) (hE : 0 ≤ E)
    (hLower : ∀ i < j,A i=B i)
    (hError : ‖f-∑ i ∈ Finset.range (j+1),A i/(h:ℂ)^i‖+
      ‖f-∑ i ∈ Finset.range (j+1),B i/(h:ℂ)^i‖ ≤
        F/h^(j+1)+E*Real.exp (-a*h)) :
    ‖A j-B j‖ ≤ (F+E*(a⁻¹)^(j+1)*((j+1).factorial:ℝ))/h := by
  have hsum : (∑ i ∈ Finset.range j,A i/(h:ℂ)^i)=
      ∑ i ∈ Finset.range j,B i/(h:ℂ)^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hLower i (Finset.mem_range.mp hi)]
  have heq : (A j-B j)/(h:ℂ)^j=
      (f-∑ i ∈ Finset.range (j+1),B i/(h:ℂ)^i)-
        (f-∑ i ∈ Finset.range (j+1),A i/(h:ℂ)^i) := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,hsum]
    ring
  have ht : ‖A j-B j‖/h^j ≤ F/h^(j+1)+E*Real.exp (-a*h) := by
    calc
      _ = ‖(A j-B j)/(h:ℂ)^j‖ := by
        rw [norm_div,norm_pow,Complex.norm_of_nonneg hh.le]
      _ ≤ ‖f-∑ i ∈ Finset.range (j+1),B i/(h:ℂ)^i‖+
          ‖f-∑ i ∈ Finset.range (j+1),A i/(h:ℂ)^i‖ := by
        rw [heq]
        exact norm_sub_le _ _
      _ ≤ F/h^(j+1)+E*Real.exp (-a*h) := by simpa only [add_comm] using hError
  have hexp : Real.exp (-a*h) ≤ (a⁻¹)^(j+1)*((j+1).factorial:ℝ)/h^(j+1) := by
    simpa only [neg_mul] using WP.Analysis.exp_neg_factorial_bound a h ha hh (j+1)
  have hb := ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hE))
  have hm := (div_le_iff₀ (pow_pos hh j)).mp hb
  convert hm using 1
  rw [pow_succ]
  field_simp
  ring

end WP.HigherOrder.V5
