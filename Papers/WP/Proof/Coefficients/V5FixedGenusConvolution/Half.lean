import Papers.WP.Proof.Analysis.Painleve.CCH.FiniteLogReturnBudget
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators
namespace WP.V5.FixedGenusConvolution

/-- The only singular stable exponent is alpha=1/2. Splitting at the
midpoint gives a uniform elementary convolution bound. -/
theorem half_convolution_point_bound (n i:ℕ)(hi:i≤n):
 1/Real.sqrt ((i:ℝ)+1)*(1/Real.sqrt ((n-i:ℕ)+1:ℝ))≤
  (2/Real.sqrt ((n:ℝ)+1))*(1/Real.sqrt ((i:ℝ)+1)+1/Real.sqrt ((n-i:ℕ)+1:ℝ)):=by
 have hn:0<Real.sqrt ((n:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
 have hI:0<Real.sqrt ((i:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
 have hR:0<Real.sqrt ((n-i:ℕ)+1:ℝ):=Real.sqrt_pos.mpr (by positivity)
 have hsN:=Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
 have hsI:=Real.sq_sqrt (show 0≤(i:ℝ)+1 by positivity)
 have hsR:=Real.sq_sqrt (show 0≤((n-i:ℕ)+1:ℝ) by positivity)
 have hCast:((n-i:ℕ)+1:ℝ)=(n:ℝ)-(i:ℝ)+1:=by rw [Nat.cast_sub hi]
 by_cases hSmall:2*i≤n
 · have hNI:(2:ℝ)*(i:ℝ)≤(n:ℝ):=by exact_mod_cast hSmall
   have hBig:Real.sqrt ((n:ℝ)+1)≤2*Real.sqrt ((n-i:ℕ)+1:ℝ):=by nlinarith
   have hInv:1/Real.sqrt ((n-i:ℕ)+1:ℝ)≤2/Real.sqrt ((n:ℝ)+1):=
    (div_le_div_iff₀ hR hn).mpr (by simpa only [one_mul] using hBig)
   calc
    _≤(1/Real.sqrt ((i:ℝ)+1))*(2/Real.sqrt ((n:ℝ)+1)):=
     mul_le_mul_of_nonneg_left hInv (by positivity)
    _=(2/Real.sqrt ((n:ℝ)+1))*(1/Real.sqrt ((i:ℝ)+1)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
 · have hNI:(n:ℝ)≤2*(i:ℝ):=by exact_mod_cast (show n≤2*i by omega)
   have hBig:Real.sqrt ((n:ℝ)+1)≤2*Real.sqrt ((i:ℝ)+1):=by nlinarith
   have hInv:1/Real.sqrt ((i:ℝ)+1)≤2/Real.sqrt ((n:ℝ)+1):=
    (div_le_div_iff₀ hI hn).mpr (by simpa only [one_mul] using hBig)
   calc
    _≤(2/Real.sqrt ((n:ℝ)+1))*(1/Real.sqrt ((n-i:ℕ)+1:ℝ)):=
     mul_le_mul_of_nonneg_right hInv (by positivity)
    _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Actual finite power-sum control at the critical half exponent. -/
theorem half_convolution_le_eight (n:ℕ):
 (∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1)*(1/Real.sqrt ((n-i:ℕ)+1:ℝ)))≤8:=by
 have hn:0<Real.sqrt ((n:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
 have hs:=WP.Analysis.PainleveFiniteBulk.finite_inverse_sqrt_sum (n+1)
 have hRev:(∑i∈Finset.range (n+1),1/Real.sqrt ((n-i:ℕ)+1:ℝ))=
   ∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1):=by
  simpa only [Nat.add_sub_cancel_right] using
   Finset.sum_range_reflect (fun i:ℕ=>1/Real.sqrt ((i:ℝ)+1)) (n+1)
 have hs':(∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1))≤2*Real.sqrt ((n:ℝ)+1):=by
  simpa only [Nat.cast_add,Nat.cast_one] using hs
 calc
  _≤∑i∈Finset.range (n+1),(2/Real.sqrt ((n:ℝ)+1))*
    (1/Real.sqrt ((i:ℝ)+1)+1/Real.sqrt ((n-i:ℕ)+1:ℝ)):=by
   apply Finset.sum_le_sum
   intro i hi
   exact half_convolution_point_bound n i (by have:=Finset.mem_range.mp hi;omega)
  _=(2/Real.sqrt ((n:ℝ)+1))*
    ((∑i∈Finset.range (n+1),1/Real.sqrt ((i:ℝ)+1))+
     ∑i∈Finset.range (n+1),1/Real.sqrt ((n-i:ℕ)+1:ℝ)):=by
   rw [←Finset.mul_sum,Finset.sum_add_distrib]
  _≤(2/Real.sqrt ((n:ℝ)+1))*(4*Real.sqrt ((n:ℝ)+1)):=by
   rw [hRev]
   exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  _=8:=by field_simp;norm_num

end WP.V5.FixedGenusConvolution
