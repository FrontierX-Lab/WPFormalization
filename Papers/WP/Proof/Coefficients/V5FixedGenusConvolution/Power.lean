import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Half

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace WP.V5.FixedGenusConvolution

lemma half_successor_power (n:ℕ):
 ((n:ℝ)+1)^((1/2:ℝ)-1)=1/Real.sqrt ((n:ℝ)+1):=by
 rw [show (1/2:ℝ)-1=-(1/2:ℝ) by ring,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]
 simp only [one_div]

lemma power_convolution_comm (a b:ℝ)(n:ℕ):
 (∑i∈Finset.range (n+1),((i:ℝ)+1)^(a-1)*(((n-i:ℕ):ℝ)+1)^(b-1))=
  ∑i∈Finset.range (n+1),((i:ℝ)+1)^(b-1)*(((n-i:ℕ):ℝ)+1)^(a-1):=by
 rw [←Finset.sum_range_reflect (fun i:ℕ=>((i:ℝ)+1)^(a-1)*(((n-i:ℕ):ℝ)+1)^(b-1)) (n+1)]
 apply Finset.sum_congr rfl
 intro i hi
 have hni:i≤n:=by have:=Finset.mem_range.mp hi;omega
 simp only [Nat.add_sub_cancel_right,Nat.sub_sub_self hni]
 ring

lemma power_convolution_positive (a b:ℝ)(ha:1≤a)(hb:1≤b)(n:ℕ):
 (∑i∈Finset.range (n+1),((i:ℝ)+1)^(a-1)*(((n-i:ℕ):ℝ)+1)^(b-1))≤
  ((n:ℝ)+1)^(a+b-1):=by
 have hBase:0<(n:ℝ)+1:=by positivity
 calc
  _≤∑_i∈Finset.range (n+1),((n:ℝ)+1)^(a-1)*((n:ℝ)+1)^(b-1):=by
   apply Finset.sum_le_sum
   intro i hi
   have hin:i≤n:=by have:=Finset.mem_range.mp hi;omega
   have hiR:(i:ℝ)≤(n:ℝ):=by exact_mod_cast hin
   have hsub:((n-i:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast (Nat.sub_le n i)
   exact mul_le_mul
    (Real.rpow_le_rpow (by positivity) (by linarith:((i:ℝ)+1)≤(n:ℝ)+1) (by linarith))
    (Real.rpow_le_rpow (by positivity) (by linarith:((n-i:ℕ):ℝ)+1≤(n:ℝ)+1) (by linarith))
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hBase.le _)
  _=((n:ℝ)+1)*(((n:ℝ)+1)^(a-1)*((n:ℝ)+1)^(b-1)):=by
   simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  _=((n:ℝ)+1)^(1+(a-1)+(b-1)):=by
   rw [Real.rpow_add hBase,Real.rpow_add hBase,Real.rpow_one]
   ring
  _=_:=by congr 1;ring

lemma power_convolution_half_positive (b:ℝ)(hb:1≤b)(n:ℕ):
 (∑i∈Finset.range (n+1),((i:ℝ)+1)^((1/2:ℝ)-1)*(((n-i:ℕ):ℝ)+1)^(b-1))≤
  2*((n:ℝ)+1)^((1/2:ℝ)+b-1):=by
 have hBase:0<(n:ℝ)+1:=by positivity
 have hs:=WP.Analysis.PainleveFiniteBulk.finite_inverse_sqrt_sum (n+1)
 have hs':(∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1))≤2*Real.sqrt ((n:ℝ)+1):=by
  simpa only [Nat.cast_add,Nat.cast_one] using hs
 calc
  _≤∑i∈Finset.range (n+1),(1/Real.sqrt ((i:ℝ)+1))*((n:ℝ)+1)^(b-1):=by
   apply Finset.sum_le_sum
   intro i _
   rw [half_successor_power]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n i) 1) (by linarith)
  _=(∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1))*((n:ℝ)+1)^(b-1):=by rw [Finset.sum_mul]
  _≤(2*Real.sqrt ((n:ℝ)+1))*((n:ℝ)+1)^(b-1):=
   mul_le_mul_of_nonneg_right hs' (Real.rpow_nonneg hBase.le _)
  _=2*(((n:ℝ)+1)^((1/2:ℝ))*((n:ℝ)+1)^(b-1)):=by rw [Real.sqrt_eq_rpow];ring
  _=2*((n:ℝ)+1)^((1/2:ℝ)+(b-1)):=by rw [Real.rpow_add hBase]
  _=_:=by congr 1;congr 1;ring

/-- Exact exponent class of every fixed stable WP factor. A universal
constant controls the discrete power-law convolution; no asymptotic or
coefficient bound is assumed in this elementary numerical lemma. -/
theorem stable_power_convolution_bound (a b:ℝ)
 (ha:a=(1/2:ℝ)∨1≤a)(hb:b=(1/2:ℝ)∨1≤b)(n:ℕ):
 (∑i∈Finset.range (n+1),((i:ℝ)+1)^(a-1)*(((n-i:ℕ):ℝ)+1)^(b-1))≤
  8*((n:ℝ)+1)^(a+b-1):=by
 rcases ha with rfl|ha
 · rcases hb with rfl|hb
   · simp only [half_successor_power,show (1/2:ℝ)+1/2-1=0 by ring,Real.rpow_zero,mul_one]
     exact half_convolution_le_eight n
   · exact (power_convolution_half_positive b hb n).trans
      (mul_le_mul_of_nonneg_right (by norm_num: (2:ℝ)≤8) (Real.rpow_nonneg (by positivity) _))
 · rcases hb with rfl|hb
   · rw [power_convolution_comm]
     have h:=power_convolution_half_positive a ha n
     have he:(1/2:ℝ)+a-1=a+1/2-1:=by ring
     rw [he] at h
     exact h.trans (mul_le_mul_of_nonneg_right (by norm_num:(2:ℝ)≤8) (Real.rpow_nonneg (by positivity) _))
   · exact (power_convolution_positive a b ha hb n).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) (by norm_num))

end WP.V5.FixedGenusConvolution
