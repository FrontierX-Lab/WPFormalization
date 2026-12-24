import Papers.WP.Proof.HigherOrder.V5SlitComparisonDefinitions

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder.Repr2

lemma slit_principal_sqrt_square (z : ℂ) : (Complex.sqrt z)^2=z := by
  rw [Complex.sqrt,←Complex.cpow_mul_nat]
  norm_num

lemma slit_reciprocal_roots (w : ℂ) :
    (w+Complex.sqrt (w^2-1))*(w-Complex.sqrt (w^2-1))=1 := by
  calc
    _ = w^2-(Complex.sqrt (w^2-1))^2 := by ring
    _ = 1 := by rw [slit_principal_sqrt_square];ring

lemma slit_max_root_norm_ge_one (w : ℂ) :
    1 ≤ max ‖w+Complex.sqrt (w^2-1)‖ ‖w-Complex.sqrt (w^2-1)‖ := by
  have hp : ‖w+Complex.sqrt (w^2-1)‖*‖w-Complex.sqrt (w^2-1)‖=1 := by
    rw [←norm_mul,slit_reciprocal_roots,norm_one]
  by_contra hn
  have hm := max_lt_iff.mp (not_le.mp hn)
  nlinarith [norm_nonneg (w+Complex.sqrt (w^2-1)),norm_nonneg (w-Complex.sqrt (w^2-1))]

lemma slit_green_upper (r : ℝ) (w : ℂ) (hw : ‖w‖ ≤ r) :
    slitGreen w ≤ Real.log (r+Real.sqrt (r^2+1)) := by
  have hr : 0 ≤ r := (norm_nonneg w).trans hw
  have hs : ‖Complex.sqrt (w^2-1)‖^2=‖w^2-1‖ := by
    rw [←norm_pow,slit_principal_sqrt_square]
  have ht : ‖w^2-1‖ ≤ r^2+1 := by
    calc
      _ ≤ ‖w^2‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ r^2+1 := by rw [norm_pow,norm_one];nlinarith [norm_nonneg w]
  have hsq : ‖Complex.sqrt (w^2-1)‖ ≤ Real.sqrt (r^2+1) := by
    have he := Real.sq_sqrt (show 0 ≤ r^2+1 by positivity)
    nlinarith [Real.sqrt_nonneg (r^2+1),norm_nonneg (Complex.sqrt (w^2-1))]
  unfold slitGreen
  apply Real.log_le_log (zero_lt_one.trans_le (slit_max_root_norm_ge_one w))
  apply max_le
  · exact (norm_add_le _ _).trans (add_le_add hw hsq)
  · exact (norm_sub_le _ _).trans (add_le_add hw hsq)

lemma slit_green_lower_circle (r : ℝ) (hr : 1 ≤ r) (w : ℂ) (hw : ‖w‖=r) :
    Real.log (r+Real.sqrt (r^2-1)) ≤ slitGreen w := by
  let a : ℝ := ‖w+Complex.sqrt (w^2-1)‖
  let b : ℝ := ‖w-Complex.sqrt (w^2-1)‖
  let m : ℝ := max a b
  have hp : a*b=1 := by dsimp only [a,b];rw [←norm_mul,slit_reciprocal_roots,norm_one]
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hm : 1 ≤ m := slit_max_root_norm_ge_one w
  have hsum : 2*r ≤ a+b := by
    have he : (w+Complex.sqrt (w^2-1))+(w-Complex.sqrt (w^2-1))=(2:ℂ)*w := by ring
    have ht := norm_add_le (w+Complex.sqrt (w^2-1)) (w-Complex.sqrt (w^2-1))
    rw [he,norm_mul,Complex.norm_ofNat,hw] at ht
    exact ht
  have hrm : r ≤ m := by
    have ham : a ≤ m := le_max_left _ _
    have hbm : b ≤ m := le_max_right _ _
    linarith
  have hmId : m*(a+b)=m^2+1 := by
    rcases le_total a b with h | h
    · dsimp only [m]
      rw [max_eq_right h]
      nlinarith only [hp]
    · dsimp only [m]
      rw [max_eq_left h]
      nlinarith only [hp]
  have hpoly : 2*r*m ≤ m^2+1 := by
    have ht := mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hm)
    rw [hmId] at ht
    nlinarith only [ht]
  have hs : Real.sqrt (r^2-1) ≤ m-r := by
    have hn : 0 ≤ r^2-1 := by nlinarith only [hr]
    have he := Real.sq_sqrt hn
    nlinarith only [hpoly,he,Real.sqrt_nonneg (r^2-1),sub_nonneg.mpr hrm]
  apply Real.log_le_log (show 0 < r+Real.sqrt (r^2-1) from by positivity)
  change r+Real.sqrt (r^2-1) ≤ m
  linarith only [hs]

end WP.HigherOrder.V5
