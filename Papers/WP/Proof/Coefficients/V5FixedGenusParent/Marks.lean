import Papers.WP.Proof.Coefficients.V5FixedGenusParent.Normalization
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.LiteralPowers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter
open scoped Topology
universe u v
namespace WP.V5.FixedGenusParent
open WP WP.External WP.V5.Stage1.FixedGenusTails

/-- Exact actual fixed-genus marking/shift ratio. This contains the source
one- and two-carrier root constants, including a=0,1 and genus zero.
It does not assert any cap-convolution or growing-genus uniformity. -/
theorem actual_fixed_genus_marked_parent_ratio (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g a c:ℕ)(hc:1≤c):
 Tendsto (fun n:ℕ=>
  realCoeff (iteratedDeriv c (Phi P g)) (n-a)/
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1)) atTop
  (𝓝 (xCritical^((a:ℤ)-(c:ℤ)))):=by
 obtain ⟨C,hC,hMark⟩:=actual_shifted_markings_common_constant P G g
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 have hDen:=hMark 1 1
 have hNum:=hMark c a
 have hRatio:Tendsto (fun n:ℕ=>((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 1):=by
  simpa only [Real.rpow_eq_pow,Real.rpow_one] using successor_index_power_ratio 1
 have ht:=((hNum.div hDen (div_ne_zero hC.ne' (pow_ne_zero _ hx.ne'))).mul_const
  (xCritical^a/xCritical)).mul (hRatio.pow (c-1))
 simp only [one_pow,mul_one] at ht
 have hLimit:(C/xCritical^c)/(C/xCritical^1)*(xCritical^a/xCritical)=
   xCritical^((a:ℤ)-(c:ℤ)):=by
  rw [zpow_sub₀ hx.ne',zpow_natCast,zpow_natCast]
  simp only [pow_one]
  field_simp
 rw [hLimit] at ht
 apply ht.congr'
 filter_upwards [eventually_ge_atTop (max a 1)] with n hn
 have hna:a≤n:=(le_max_left _ _).trans hn
 have hn1:1≤n:=(le_max_right _ _).trans hn
 have hnpos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 let b:ℝ:=(5*(g:ℝ)-5)/2
 have he1:(5*(g:ℝ)-5)/2+(1:ℕ)-1=b:=by dsimp [b];ring
 have hec:(5*(g:ℝ)-5)/2+(c:ℝ)-1=b+(c-1:ℕ):=by
  rw [Nat.cast_sub hc]
  dsimp [b]
  norm_num
  ring
 have hp:Real.rpow ((n:ℝ)+1) b≠0:=(Real.rpow_pos_of_pos (by positivity) b).ne'
 simp only [Pi.div_apply]
 rw [he1,hec]
 simp only [Real.rpow_eq_pow] at hp ⊢
 rw [Real.rpow_add_natCast (by positivity:(n:ℝ)+1≠0),
  pow_sub₀ xCritical hx.ne' hna,pow_sub₀ xCritical hx.ne' hn1]
 simp only [pow_one,div_pow]
 by_cases hd:realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)=0
 · simp only [hd,zero_mul,zero_div,div_zero]
 · field_simp [hx.ne',hp,hd,hnpos.ne']

/-- The literal original parent coefficient is positive eventually for
EVERY fixed genus, rather than assumed nonzero in a ratio statement. -/
theorem actual_parent_coefficient_eventually_positive (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g:ℕ):
 ∀ᶠn in atTop,0<realCoeff (iteratedDeriv 1 (Phi P g)) (n-1):=by
 obtain ⟨C,hC,hMark⟩:=actual_shifted_markings_common_constant P G g
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 filter_upwards [(hMark 1 1).eventually (eventually_gt_nhds (div_pos hC (pow_pos hx 1)))] with n hn
 have hPow:0<Real.rpow ((n:ℝ)+1) ((5*(g:ℝ)-5)/2+(1:ℕ)-1):=
  Real.rpow_pos_of_pos (by positivity) _
 have hProd:0<realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1):=
  by simpa only [zero_mul] using (lt_div_iff₀ hPow).mp hn
 exact (mul_pos_iff_of_pos_right (pow_pos hx _)).mp hProd

end WP.V5.FixedGenusParent
