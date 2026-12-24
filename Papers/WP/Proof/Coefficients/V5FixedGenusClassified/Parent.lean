import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Allocations
import Papers.WP.Proof.Coefficients.V5FixedGenusParent.Normalization

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.FixedGenusParent

/-- A fixed critical coefficient power is divided by the actual same-Phi
parent and the original labelled n/n^c prefactor. The parent's lower bound
is proved from MZ; no ratio or desired graph estimate is assumed. -/
lemma critical_power_actual_parent_bound {α:Type*}(P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g a c:ℕ)(hc:1≤c)(S:Set α)
 (F:α→PowerSeries ℝ)(gamma C:ℝ)(hC:0<C)
 (hF:∀x∈S,∀j:ℕ,0≤PowerSeries.coeff j (F x)*xCritical^j ∧
  PowerSeries.coeff j (F x)*xCritical^j≤C*Real.rpow ((j:ℝ)+1) gamma):
 ∃K:ℝ,0<K ∧∀ᶠn:ℕ in atTop,∀x∈S,
  0≤((n:ℝ)*PowerSeries.coeff (n-a) (F x)/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c ∧
  ((n:ℝ)*PowerSeries.coeff (n-a) (F x)/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c≤
    K*Real.rpow ((n:ℝ)+1) (gamma-(5*(g:ℝ)-5)/2-(c-1:ℕ)):=by
 obtain ⟨C0,hC0,hLim⟩:=actual_shifted_markings_common_constant P G g
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 let beta:ℝ:=(5*(g:ℝ)-5)/2
 let L:ℝ:=C0/xCritical/2
 let E:ℝ:=xCritical^a/xCritical
 have hL:0<L:=div_pos (div_pos hC0 hx) (by norm_num)
 have hE:0<E:=div_pos (pow_pos hx _) hx
 have hParent:Tendsto (fun n:ℕ=>realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1)/
   Real.rpow ((n:ℝ)+1) beta) atTop (𝓝 (C0/xCritical)):=by
  simpa only [beta,Nat.cast_one,add_sub_cancel_right,pow_one] using hLim 1 1
 have hLow:∀ᶠn:ℕ in atTop,L<realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1)/
   Real.rpow ((n:ℝ)+1) beta:=hParent.eventually (eventually_gt_nhds (by dsimp [L];linarith [div_pos hC0 hx]))
 have hShift:∀ᶠn:ℕ in atTop,Real.rpow (((n-a:ℕ):ℝ)+1) gamma≤2*Real.rpow ((n:ℝ)+1) gamma:=by
  filter_upwards [(backward_power_ratio_tendsto a gamma).eventually (eventually_lt_nhds (by norm_num:(1:ℝ)<2))] with n hn
  simp only [Real.rpow_eq_pow] at hn ⊢
  rw [Real.div_rpow (by positivity) (by positivity)] at hn
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) gamma)).mp hn.le
 let K:ℝ:=(2*C/L)*E*2^(c-1)
 have hK:0<K:=mul_pos (mul_pos (div_pos (mul_pos (by norm_num) hC) hL) hE) (by positivity)
 refine ⟨K,hK,?_⟩
 filter_upwards [hLow,hShift,eventually_ge_atTop (max a 1)] with n hn hs hnmax
 intro x hxS
 have hna:a≤n:=(le_max_left _ _).trans hnmax
 have hn1:1≤n:=(le_max_right _ _).trans hnmax
 have hnpos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 have hnR:(1:ℝ)≤n:=by exact_mod_cast hn1
 have hBase:0<(n:ℝ)+1:=by positivity
 let num:ℝ:=PowerSeries.coeff (n-a) (F x)*xCritical^(n-a)
 let den:ℝ:=realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1)
 have hnum:0≤num:=(hF x hxS (n-a)).1
 have hden:0<den:=by
  have hh:0<den/Real.rpow ((n:ℝ)+1) beta:=hL.trans (by exact hn)
  simpa only [zero_mul] using (lt_div_iff₀ (Real.rpow_pos_of_pos hBase beta)).mp hh
 have hNumUp:num/Real.rpow ((n:ℝ)+1) gamma≤2*C:=by
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hBase gamma)).mpr
  exact ((hF x hxS (n-a)).2.trans (mul_le_mul_of_nonneg_left hs hC.le)).trans_eq (by simp only [Real.rpow_eq_pow];ring)
 have hRatio:0≤(num/Real.rpow ((n:ℝ)+1) gamma)/(den/Real.rpow ((n:ℝ)+1) beta) ∧
  (num/Real.rpow ((n:ℝ)+1) gamma)/(den/Real.rpow ((n:ℝ)+1) beta)≤2*C/L:=by
  refine ⟨div_nonneg (div_nonneg hnum (Real.rpow_pos_of_pos hBase _).le)
   (div_pos hden (Real.rpow_pos_of_pos hBase _)).le,?_⟩
  exact div_le_div₀ (by positivity) hNumUp hL hn.le
 have hNat:(((n:ℝ)+1)/(n:ℝ))^(c-1)≤(2:ℝ)^(c-1):=
  pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hnpos).mpr (by linarith)) _
 have hExact:((n:ℝ)*PowerSeries.coeff (n-a) (F x)/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c=
   ((num/Real.rpow ((n:ℝ)+1) gamma)/(den/Real.rpow ((n:ℝ)+1) beta))*E*
    (((n:ℝ)+1)/(n:ℝ))^(c-1)*Real.rpow ((n:ℝ)+1) (gamma-beta-(c-1:ℕ)):=by
  have hcEq:c=(c-1)+1:=by omega
  have hpG:(Real.rpow ((n:ℝ)+1) gamma)≠0:=(Real.rpow_pos_of_pos hBase _).ne'
  have hpB:(Real.rpow ((n:ℝ)+1) beta)≠0:=(Real.rpow_pos_of_pos hBase _).ne'
  have hd:realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)≠0:=by
   exact (mul_pos_iff_of_pos_right (pow_pos hx _)).mp hden |>.ne'
  dsimp only [num,den,E]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub hBase,Real.rpow_sub hBase,Real.rpow_natCast,
   pow_sub₀ xCritical hx.ne' hna,pow_sub₀ xCritical hx.ne' hn1]
  simp only [pow_one,div_pow]
  conv_lhs=>rw [hcEq,pow_succ]
  field_simp [hx.ne',hnpos.ne',hd,hpG,hpB]
 rw [hExact]
 refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hRatio.1 hE.le) (by positivity))
   (Real.rpow_nonneg hBase.le _),?_⟩
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul (mul_le_mul_of_nonneg_right hRatio.2 hE.le) hNat (by positivity)
   (mul_nonneg (div_pos (by positivity) hL).le hE.le))
  (Real.rpow_nonneg hBase.le _)

end WP.V5.FixedGenusClassified
