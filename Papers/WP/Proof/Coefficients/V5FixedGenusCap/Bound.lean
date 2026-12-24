import Papers.WP.Proof.Coefficients.V5FixedGenusParent.Products
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.BoundaryTails

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v
open Filter
open scoped Topology BigOperators
namespace WP.V5.FixedGenusCap
open WP WP.External WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.BoundaryGraph WP.V5.FixedGenusParent

/-- A genuine fixed-positive-genus root domination for ALL backward
indices, uniform on its full physical box. The denominator is the actual
SAME-genus parent coefficient; its lower bound is derived from MZ. -/
theorem actual_stable_root_backward_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g c:ℕ)(hg:1≤g)(hc:1≤c)
 (L0:ℝ)(hL0:0≤L0):
 ∃K:ℝ,0<K ∧∀ᶠn:ℕ in atTop,∀L:Fin c→ℝ,(∀i,L i∈Set.Icc (0:ℝ) L0)→
  ∀j:ℕ,j≤n→0≤boundaryCoefficient P G g c L j*xCritical^j/
   (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1))/((n:ℝ)+1)^(c-1) ∧
   boundaryCoefficient P G g c L j*xCritical^j/
   (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1))/((n:ℝ)+1)^(c-1)≤K:=by
 obtain ⟨D,hD,hB⟩:=bounded_boundary_critical_coefficients P G g c hc L0 hL0
 obtain ⟨C,hC,hLim⟩:=actual_shifted_markings_common_constant P G g
 let beta:ℝ:=(5*(g:ℝ)-5)/2
 have hgR:(1:ℝ)≤g:=by exact_mod_cast hg
 have hcR:(1:ℝ)≤c:=by exact_mod_cast hc
 have hbeta:0≤beta:=by dsimp [beta];linarith
 have hroot:0≤beta+(c-1:ℕ):=by positivity
 have hlim:Tendsto (fun n:ℕ=>realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1)/
   Real.rpow ((n:ℝ)+1) beta) atTop (𝓝 (C/xCritical)):=by
  simpa only [beta,pow_one,Nat.cast_one,add_sub_cancel_right] using hLim 1 1
 have hpos:0<C/xCritical:=div_pos hC Analysis.xCritical_pos_parameter
 have hLow:∀ᶠn:ℕ in atTop,C/xCritical/2<
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1)/Real.rpow ((n:ℝ)+1) beta:=
  hlim.eventually (eventually_gt_nhds (by linarith))
 refine ⟨D/(C/xCritical/2),div_pos hD (by positivity),?_⟩
 filter_upwards [hLow] with n hn
 intro L hL j hj
 let parent:ℝ:=realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1)
 have hBase:0<(n:ℝ)+1:=by positivity
 have hPower:0<Real.rpow ((n:ℝ)+1) beta:=Real.rpow_pos_of_pos hBase _
 have hpn:0<parent:=by
  have hh:0<parent/Real.rpow ((n:ℝ)+1) beta:=by
   change 0<realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1)/Real.rpow ((n:ℝ)+1) beta
   exact (half_pos hpos).trans hn
  simpa only [zero_mul] using (lt_div_iff₀ hPower).mp hh
 have he:((5*(g:ℝ)-5)/2+c-1)=beta+(c-1:ℕ):=by
  dsimp [beta];rw [Nat.cast_sub hc];norm_num;ring
 have hCoeff:=hB L hL j
 rw [he] at hCoeff
 have hPowLe:Real.rpow ((j:ℝ)+1) (beta+(c-1:ℕ))≤
   Real.rpow ((n:ℝ)+1) (beta+(c-1:ℕ)):=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1) hroot
 have hUp:boundaryCoefficient P G g c L j*xCritical^j≤
   D*Real.rpow ((n:ℝ)+1) (beta+(c-1:ℕ)):=hCoeff.2.trans (mul_le_mul_of_nonneg_left hPowLe hD.le)
 have hNatPow:0<((n:ℝ)+1)^(c-1):=pow_pos hBase _
 have hExact:boundaryCoefficient P G g c L j*xCritical^j/parent/((n:ℝ)+1)^(c-1)=
  (boundaryCoefficient P G g c L j*xCritical^j/Real.rpow ((n:ℝ)+1) (beta+(c-1:ℕ)))/
   (parent/Real.rpow ((n:ℝ)+1) beta):=by
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_add hBase,Real.rpow_natCast]
  field_simp
 refine ⟨div_nonneg (div_nonneg hCoeff.1 hpn.le) hNatPow.le,?_⟩
 dsimp only [parent] at hExact
 rw [hExact]
 have hNumer:boundaryCoefficient P G g c L j*xCritical^j/
   Real.rpow ((n:ℝ)+1) (beta+(c-1:ℕ))≤D:=
  (div_le_iff₀ (Real.rpow_pos_of_pos hBase _)).mpr hUp
 exact div_le_div₀ hD.le hNumer (by positivity:C/xCritical/2>0) hn.le

/-- Domination in the source's literal parent-ratio normalization, with
all backward cap degrees covered by one bound. The sphere is deliberately
excluded: its root exponent is negative and needs the two-endpoint proof. -/
theorem actual_stable_root_term_uniform_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g a c:ℕ)(hg:1≤g)(hc:1≤c)
 (L0:ℝ)(hL0:0≤L0):
 ∃K:ℝ,0<K ∧∀ᶠn:ℕ in atTop,∀L:Fin c→ℝ,(∀i,L i∈Set.Icc (0:ℝ) L0)→
  ∀j:ℕ,‖if a+j≤n then boundaryCoefficient P G g c L (n-(a+j))/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1)/xCritical^j else 0‖≤K:=by
 obtain ⟨D,hD,hBound⟩:=actual_stable_root_backward_bound P G g c hg hc L0 hL0
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 let E:ℝ:=xCritical^a/xCritical
 refine ⟨D*E*2^(c-1),mul_pos (mul_pos hD (div_pos (pow_pos hx _) hx)) (by positivity),?_⟩
 filter_upwards [hBound,eventually_ge_atTop (1:ℕ)] with n hn hn1
 intro L hL j
 split_ifs with hnj
 · have hni:n-(a+j)≤n:=Nat.sub_le _ _
   have hb:=hn L hL (n-(a+j)) hni
   let t:ℝ:=boundaryCoefficient P G g c L (n-(a+j))*xCritical^(n-(a+j))/
      (realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*xCritical^(n-1))/((n:ℝ)+1)^(c-1)
   have ht0:0≤t:=hb.1
   have htD:t≤D:=hb.2
   have hnpos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
   have hnRatio:((n:ℝ)+1)/(n:ℝ)≤2:=by
    apply (div_le_iff₀ hnpos).mpr
    have hnR:(1:ℝ)≤n:=by exact_mod_cast hn1
    linarith
   have heq:boundaryCoefficient P G g c L (n-(a+j))/
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(c-1)/xCritical^j=
      t*E*(((n:ℝ)+1)/(n:ℝ))^(c-1):=by
    dsimp only [t,E]
    rw [pow_sub₀ xCritical hx.ne' hnj,pow_sub₀ xCritical hx.ne' hn1,pow_add,div_pow]
    simp only [pow_one]
    by_cases hd:realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)=0
    · simp only [hd,div_zero,zero_mul,zero_div]
    · field_simp [hd,hx.ne',hnpos.ne']
   rw [heq,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg ht0 (by dsimp [E];positivity)) (by positivity))]
   exact mul_le_mul (mul_le_mul_of_nonneg_right htD (by dsimp [E];positivity))
    (pow_le_pow_left₀ (by positivity) hnRatio _) (by positivity)
    (by dsimp [E];positivity)
 · simpa only [norm_zero] using (mul_pos (mul_pos hD (div_pos (pow_pos hx _) hx))
     (show (0:ℝ)<2^(c-1) by positivity)).le

end WP.V5.FixedGenusCap
