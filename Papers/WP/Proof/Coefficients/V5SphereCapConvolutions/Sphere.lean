import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Convolution
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Actual
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ProductEvaluation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails
open WP.V5.Stage1.CapProductTails WP.V5.FixedGenusConvolution

/-- The actual two-cap sphere convolution has TWO endpoint contributions.
The same MZ constant cancels the actual parent Phi_0', and all physical
boundary lengths (including zero) share one convergence threshold. -/
theorem actual_sphere_two_cap_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn
  (fun n:ℕ=>fun x:(Fin 1→ℝ)×(Fin 1→ℝ)=>
   PowerSeries.coeff n (boundarySeries P G 0 1 x.1*boundarySeries P G 0 1 x.2)/
    realCoeff (iteratedDeriv 1 (Phi P 0)) n)
  (fun x=>(∏i,boundaryFactor y₀ (x.1 i))*singleBoundaryValue P G 0 1 x.2 xCritical+
    (∏i,boundaryFactor y₀ (x.2 i))*singleBoundaryValue P G 0 1 x.1 xCritical)
  atTop {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i,x.2 i∈Icc (0:ℝ) L0)}:=by
 let S:Set ((Fin 1→ℝ)×(Fin 1→ℝ)):=
  {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i,x.2 i∈Icc (0:ℝ) L0)}
 let beta:ℝ:=(-5/2:ℝ)
 let A:=fun (n:ℕ)(x:(Fin 1→ℝ)×(Fin 1→ℝ))=>boundaryCoefficient P G 0 1 x.1 n*xCritical^n
 let B:=fun (n:ℕ)(x:(Fin 1→ℝ)×(Fin 1→ℝ))=>boundaryCoefficient P G 0 1 x.2 n*xCritical^n
 obtain ⟨C,hC,hMarked,hTail⟩:=actual_boundary_critical_tail_uniform P G 0
 let k:ℝ:=C/xCritical
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 have hk:0<k:=div_pos hC hx
 let a:=fun x:(Fin 1→ℝ)×(Fin 1→ℝ)=>k*(∏i,boundaryFactor y₀ (x.1 i))
 let b:=fun x:(Fin 1→ℝ)×(Fin 1→ℝ)=>k*(∏i,boundaryFactor y₀ (x.2 i))
 have hLA:TendstoUniformlyOn (fun n x=>A n x/powerTail beta n) a atTop S:=by
  intro U hU
  have hh:=(hTail 1 le_rfl L0 hL0) U hU
  filter_upwards [hh] with n hn
  intro x hxS
  simpa only [A,a,k,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,
   mul_zero,zero_sub,add_sub_cancel_right,pow_one] using hn x.1 hxS.1
 have hLB:TendstoUniformlyOn (fun n x=>B n x/powerTail beta n) b atTop S:=by
  intro U hU
  have hh:=(hTail 1 le_rfl L0 hL0) U hU
  filter_upwards [hh] with n hn
  intro x hxS
  simpa only [B,b,k,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,
   mul_zero,zero_sub,add_sub_cancel_right,pow_one] using hn x.2 hxS.2
 obtain ⟨D,hD,hBound⟩:=bounded_boundary_critical_coefficients P G 0 1 le_rfl L0 hL0
 have hA:∀n x,x∈S→0≤A n x ∧ A n x≤D*powerTail beta n:=by
  intro n x hxS
  simpa only [A,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,
   mul_zero,zero_sub,add_sub_cancel_right] using hBound x.1 hxS.1 n
 have hB:∀n x,x∈S→0≤B n x ∧ B n x≤D*powerTail beta n:=by
  intro n x hxS
  simpa only [B,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,
   mul_zero,zero_sub,add_sub_cancel_right] using hBound x.2 hxS.2 n
 let V:=fun n x=>∑i∈Finset.range (n+1),A i x*B (n-i) x
 let ell:=fun x=>a x*(∑'j,B j x)+b x*(∑'j,A j x)
 have hConv:TendstoUniformlyOn (fun n x=>V n x/powerTail beta n) ell atTop S:=
  power_tail_convolution_uniform S A B a b beta D D (by norm_num [beta]) hD hD hA hB hLA hLB
 let E:ℝ:=2*(2:ℝ)^(-beta)*tailMass beta*D*D
 have hE:0<E:=by dsimp [E];exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
  (Real.rpow_pos_of_pos (by norm_num) _)) (tailMass_pos beta (by norm_num [beta]))) hD) hD
 have hV:∀n x,x∈S→0≤V n x ∧ V n x≤E*powerTail beta n:=by
  intro n x hxS
  exact ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (hA i x hxS).1 (hB (n-i) x hxS).1),
   convolution_decay beta (by norm_num [beta]) (fun i=>A i x) (fun i=>B i x) D D hD hD
    (fun i=>hA i x hxS) (fun i=>hB i x hxS) n⟩
 have hEll:=uniform_power_tail_limit_bound S V ell beta E hV hConv
 let parent:=fun n:ℕ=>realCoeff (iteratedDeriv 1 (Phi P 0)) n*xCritical^n/powerTail beta n
 have hChosenParent:Tendsto parent atTop (𝓝 k):=by
  simpa only [parent,k,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,
   mul_zero,zero_sub,add_sub_cancel_right,pow_one] using hMarked 1
 have hInv:=hChosenParent.inv₀ hk.ne'
 have hOut:=uniform_mul_scalar S (fun n x=>V n x/powerTail beta n) ell
  (fun n=>(parent n)⁻¹) k⁻¹ E hE.le hEll hConv hInv
 have hRight:TendstoUniformlyOn
  (fun n x=>V n x/powerTail beta n*(parent n)⁻¹)
  (fun x=>(∏i,boundaryFactor y₀ (x.1 i))*singleBoundaryValue P G 0 1 x.2 xCritical+
    (∏i,boundaryFactor y₀ (x.2 i))*singleBoundaryValue P G 0 1 x.1 xCritical) atTop S:=by
  apply hOut.congr_right
  intro x _
  dsimp only [ell,a,b,k,A,B,singleBoundaryValue]
  field_simp [hx.ne',hC.ne']
 apply hRight.congr
 exact Eventually.of_forall (fun n x _=>by
  dsimp only [V,A,B,parent]
  have heq:(∑i∈Finset.range (n+1),
    boundaryCoefficient P G 0 1 x.1 i*xCritical^i*
     (boundaryCoefficient P G 0 1 x.2 (n-i)*xCritical^(n-i)))=
     PowerSeries.coeff n (boundarySeries P G 0 1 x.1*boundarySeries P G 0 1 x.2)*xCritical^n:=by
   simpa only [boundarySeries,PowerSeries.coeff_mk] using
    (critical_coeff_mul (boundarySeries P G 0 1 x.1) (boundarySeries P G 0 1 x.2) xCritical n).symm
  rw [heq]
  have hp:(powerTail beta n)≠0:=(powerTail_pos beta n).ne'
  by_cases hd:realCoeff (iteratedDeriv 1 (Phi P 0)) n=0
  · simp only [hd,zero_mul,zero_div,inv_zero,mul_zero,div_zero]
  · field_simp [hp,hd,pow_ne_zero n hx.ne'])

end WP.V5.SphereCap
