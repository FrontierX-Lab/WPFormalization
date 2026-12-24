import Papers.WP.Proof.HigherOrder.V5SlitGreenNormBounds

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder.Repr2

lemma slit_log_ratio_half (A B : ℝ) (hA : 0 < A) (hB : 1 < B) (hAB : A^2 < B) :
    Real.log A/Real.log B < 1/2 := by
  have ht := Real.log_lt_log (pow_pos hA 2) hAB
  rw [Real.log_pow] at ht
  apply (div_lt_iff₀ (Real.log_pos hB)).mpr
  norm_num at ht
  linarith

/-- All nine literal finite Green/log clauses of the source's three slit
geometries. Harmonic measure and propagation remain separate obligations. -/
lemma slit_green_three_geometries :
    (∀ w : ℂ,‖w‖ ≤ 1 → slitGreen w ≤ Real.log (1+Real.sqrt 2)) ∧
    (∀ w : ℂ,‖w‖=4 → Real.log (4+Real.sqrt 15) ≤ slitGreen w) ∧
    Real.log (1+Real.sqrt 2)/Real.log (4+Real.sqrt 15) < 1/2 ∧
    (∀ w : ℂ,‖w‖ ≤ 2 → slitGreen w ≤ Real.log (2+Real.sqrt 5)) ∧
    (∀ w : ℂ,‖w‖=16 → Real.log (16+Real.sqrt 255) ≤ slitGreen w) ∧
    1/2 < 1-Real.log (2+Real.sqrt 5)/Real.log (16+Real.sqrt 255) ∧
    (∀ w : ℂ,‖w‖ ≤ 3/2 → slitGreen w < Real.log 4) ∧
    (∀ w : ℂ,‖w‖=4 → Real.log 7 < slitGreen w) ∧
    1/4 < 1-Real.log 4/Real.log 7 := by
  have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs15 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  have hs255 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 255)
  have hb2 : Real.sqrt 2 < 3/2 := by nlinarith [Real.sqrt_nonneg 2]
  have hb5 : Real.sqrt 5 < 5/2 := by nlinarith [Real.sqrt_nonneg 5]
  have hl15 : 3 < Real.sqrt 15 := by nlinarith [Real.sqrt_nonneg 15]
  have hl255 : 15 < Real.sqrt 255 := by nlinarith [Real.sqrt_nonneg 255]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hw
    simpa only [one_pow,one_add_one_eq_two] using slit_green_upper 1 w hw
  · intro w hw
    simpa only [show (4:ℝ)^2-1=15 by norm_num] using slit_green_lower_circle 4 (by norm_num) w hw
  · apply slit_log_ratio_half _ _ (by positivity) (by linarith only [hl15])
    nlinarith only [hs2,hb2,hl15]
  · intro w hw
    simpa only [show (2:ℝ)^2+1=5 by norm_num] using slit_green_upper 2 w hw
  · intro w hw
    simpa only [show (16:ℝ)^2-1=255 by norm_num] using slit_green_lower_circle 16 (by norm_num) w hw
  · have ht := slit_log_ratio_half (2+Real.sqrt 5) (16+Real.sqrt 255) (by positivity) (by linarith only [hl255])
      (by nlinarith only [hs5,hb5,hl255])
    linarith
  · intro w hw
    apply (slit_green_upper (3/2) w hw).trans_lt
    apply Real.log_lt_log (by positivity)
    have hs := Real.sq_sqrt (show 0 ≤ (3/2:ℝ)^2+1 by norm_num)
    nlinarith [Real.sqrt_nonneg ((3/2:ℝ)^2+1)]
  · intro w hw
    apply (Real.log_lt_log (by norm_num : (0:ℝ) < 7) (show (7:ℝ) < 4+Real.sqrt 15 by linarith)).trans_le
    simpa only [show (4:ℝ)^2-1=15 by norm_num] using slit_green_lower_circle 4 (by norm_num) w hw
  · have ht := Real.log_lt_log (by norm_num : (0:ℝ) < (4:ℝ)^4) (by norm_num : (4:ℝ)^4 < (7:ℝ)^3)
    rw [Real.log_pow,Real.log_pow] at ht
    have hp : 0 < Real.log (7:ℝ) := Real.log_pos (by norm_num)
    have hratio : Real.log (4:ℝ)/Real.log 7 < 3/4 := by
      apply (div_lt_iff₀ hp).mpr
      norm_num at ht
      linarith
    linarith

end WP.HigherOrder.V5
