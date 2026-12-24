import Mathlib
noncomputable section
namespace WP.V5.Spectral.DetectorProof
open Real

lemma raw_trace_triangle (a nY n P I lead k g E corr : ℝ) (hg : 0 ≤ g) (hn : 0 ≤ n) :
  (a-nY)*I+n*P+E-(1-corr) ≤ 
   |a-nY| * |I|+n*|P|+|lead-1|+|k|/g+|E-lead-k/g|+corr := by
 have h1 := le_abs_self ((a-nY)*I)
 rw [abs_mul] at h1
 have h2 := mul_le_mul_of_nonneg_left (le_abs_self P) hn
 have h3 := le_abs_self (lead-1)
 have h4 := div_le_div_of_nonneg_right (le_abs_self k) hg
 have h5 := le_abs_self (E-lead-k/g)
 linarith

lemma geometric_scalar_budget (a D N q A I P M i j m b e : ℝ)
  (hD : 1 ≤ D) (hN : 0 ≤ N) (hA : 0 ≤ A)
  (hi : 0 ≤ i) (hj : 0 ≤ j) (hm : 0 ≤ m) (hb : 0 ≤ b) (he : 0 ≤ e)
  (hND : N*q ≤ D) (hI : |I| ≤ i*b*e)
  (hAD : A ≤ a*D)
  (hP : |P| ≤ j*q*b*e) (hM : |M| ≤ m*b*e) :
  A*|I|+N*|P|+|M| ≤ (a*i+j+m)*b*(D*e) := by
 have ht1 : A*|I| ≤ a*i*b*(D*e) := by
  calc
   _ ≤ A*(i*b*e) := mul_le_mul_of_nonneg_left hI hA
   _ ≤ (a*D)*(i*b*e) := mul_le_mul_of_nonneg_right hAD (by positivity)
   _ = _ := by ring
 have ht2 : N*|P| ≤ j*b*(D*e) := by
  calc
   _ ≤ N*(j*q*b*e) := mul_le_mul_of_nonneg_left hP hN
   _ = (N*q)*(j*b*e) := by ring
   _ ≤ D*(j*b*e) := mul_le_mul_of_nonneg_right hND (by positivity)
   _ = _ := by ring
 have ht3 : |M| ≤ m*b*(D*e) := by
  calc
   _ ≤ m*b*e := hM
   _ ≤ D*(m*b*e) := le_mul_of_one_le_left (by positivity) hD
   _ = _ := by ring
 nlinarith

lemma absorb_raw_count_budget (K F C x y R z : ℝ)
  (hK : 0 ≤ K) (hF : 0 ≤ F) (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : 0 ≤ R) (hz : 0 ≤ z)
  (hC : 4*(K+F+1) ≤ C) :
  4*(K*x+F*y+R+z) ≤ C*(x+y+R+z) := by
 have hcK : 4*K ≤ C := by linarith
 have hcF : 4*F ≤ C := by linarith
 have hc1 : 4 ≤ C := by linarith
 nlinarith [mul_nonneg (sub_nonneg.mpr hcK) hx,
  mul_nonneg (sub_nonneg.mpr hcF) hy,mul_nonneg (sub_nonneg.mpr hc1) hR,
  mul_nonneg (sub_nonneg.mpr hc1) hz]

end WP.V5.Spectral.DetectorProof
