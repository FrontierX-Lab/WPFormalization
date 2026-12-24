import Mathlib
noncomputable section
namespace WP.HigherOrder.V5
lemma fourth_root_minimum_inverse_scale (h k : ℝ) (hh : 1 ≤ h)
    (hk : Real.rpow h (1/4:ℝ) ≤ k) :
    1/(min h k)^4 ≤ 1/h := by
  have hh0 : 0 < h := by linarith
  have hr0 : 0 < Real.rpow h (1/4:ℝ) := Real.rpow_pos_of_pos hh0 _
  have hrh : Real.rpow h (1/4:ℝ) ≤ h := by
    calc
      _ ≤ Real.rpow h (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1/4:ℝ) ≤ 1)
      _ = h := Real.rpow_one h
  have hm : Real.rpow h (1/4:ℝ) ≤ min h k := le_min hrh hk
  have hm0 : 0 < min h k := hr0.trans_le hm
  have hp : h ≤ (min h k)^4 := by
    calc
      h = (Real.rpow h (1/4:ℝ))^4 := by
        change h = (h ^ (1/4:ℝ)) ^ (4:ℕ)
        rw [←Real.rpow_mul_natCast hh0.le]
        norm_num
      _  ≤  _ := pow_le_pow_left₀ hr0.le hm 4
  exact one_div_le_one_div_of_le hh0 hp
end WP.HigherOrder.V5
