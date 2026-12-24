import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Planar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails
open WP.V5.Stage1.CapProductTails WP.V5.Stage1.ActualBoundaryGraph WP.V5.FixedGenusConvolution

/-- The FULL second sphere convolution identity: the unique actual K2
factor has the slow tail, so no endpoint contribution from a K1 cap
survives. Every finite cap family and the whole physical box are retained. -/
theorem actual_sphere_mixed_cap_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn
  (fun n:ℕ=>fun x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ)=>
   PowerSeries.coeff n (boundarySeries P G 0 2 x.1*capProductSeries P G b (fun _=>1) x.2)/
    realCoeff (iteratedDeriv 2 (Phi P 0)) n)
  (fun x=>(∏i,boundaryFactor y₀ (x.1 i))*capProductValue P G b (fun _=>1) x.2 xCritical)
  atTop {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}:=by
 let S:Set ((Fin 2→ℝ)×(Fin b→Fin 1→ℝ)):=
  {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}
 let beta:ℝ:=(-3/2:ℝ)
 let A:=fun (n:ℕ)(x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ))=>boundaryCoefficient P G 0 2 x.1 n*xCritical^n
 let B:=fun (n:ℕ)(x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ))=>
  PowerSeries.coeff n (capProductSeries P G b (fun _=>1) x.2)*xCritical^n
 obtain ⟨C,hC,hMarked,hTail⟩:=actual_boundary_critical_tail_uniform P G 0
 let k:ℝ:=C/xCritical^2
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 have hk:0<k:=div_pos hC (pow_pos hx _)
 let a:=fun x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ)=>k*(∏i,boundaryFactor y₀ (x.1 i))
 have hLA:TendstoUniformlyOn (fun n x=>A n x/powerTail beta n) a atTop S:=by
  intro U hU
  have hh:=(hTail 2 (by norm_num) L0 hL0) U hU
  filter_upwards [hh] with n hn
  intro x hxS
  simpa only [A,a,k,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_ofNat,
   mul_zero,zero_sub,show (-5/2:ℝ)+2-1=(-3/2:ℝ) by ring] using hn x.1 hxS.1
 obtain ⟨Da,hDa,hAB⟩:=bounded_boundary_critical_coefficients P G 0 2 (by norm_num) L0 hL0
 have hA:∀n x,x∈S→0≤A n x ∧ A n x≤Da*powerTail beta n:=by
  intro n x hxS
  simpa only [A,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_ofNat,
   mul_zero,zero_sub,show (-5/2:ℝ)+2-1=(-3/2:ℝ) by ring] using hAB x.1 hxS.1 n
 obtain ⟨Db,hDb,hBB⟩:=degree_one_cap_product_tail P G b L0 hL0
 have hBfast:∀n x,x∈S→0≤B n x ∧ B n x≤Db*powerTail (-5/2) n:=by
  intro n x hxS
  exact hBB x.2 hxS.2 n
 have hB:∀n x,x∈S→0≤B n x ∧ B n x≤Db*powerTail beta n:=by
  intro n x hxS
  refine ⟨(hBfast n x hxS).1,(hBfast n x hxS).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
   (by have := Nat.cast_nonneg (α:=ℝ) n;linarith) (by norm_num [beta])) hDb.le
 have hBFastRatio:∀n x,x∈S→0≤B n x/powerTail beta n ∧
   B n x/powerTail beta n≤Db/((n:ℝ)+1):=by
  intro n x hxS
  refine ⟨div_nonneg (hBfast n x hxS).1 (powerTail_pos beta n).le,?_⟩
  calc
   _≤Db*powerTail (-5/2) n/powerTail beta n:=
    div_le_div_of_nonneg_right (hBfast n x hxS).2 (powerTail_pos beta n).le
   _=Db/((n:ℝ)+1):=by
    dsimp only [powerTail,beta]
    rw [mul_div_assoc,←Real.rpow_sub (by positivity),show (-5/2:ℝ)-(-3/2)= -1 by ring,
     Real.rpow_neg_one,div_eq_mul_inv]
 have hDecay:Tendsto (fun n:ℕ=>Db/((n:ℝ)+1)) atTop (𝓝 0):=by
  have hNat:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
   simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have hh:=(tendsto_inv_atTop_zero.comp hNat).const_mul Db
  simpa only [Function.comp_def,mul_zero,div_eq_mul_inv] using hh
 have hLB:TendstoUniformlyOn (fun n x=>B n x/powerTail beta n) (fun _=>0) atTop S:=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  filter_upwards [hDecay.eventually (eventually_lt_nhds heps)] with n hn
  intro x hxS
  have hb:=hBFastRatio n x hxS
  simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hb.1] using hb.2.trans_lt hn
 let V:=fun n x=>∑i∈Finset.range (n+1),A i x*B (n-i) x
 let ell:=fun x=>a x*(∑'j,B j x)
 have hConv:TendstoUniformlyOn (fun n x=>V n x/powerTail beta n) ell atTop S:=by
  simpa only [zero_mul,add_zero] using
   power_tail_convolution_uniform S A B a (fun _=>0) beta Da Db
    (by norm_num [beta]) hDa hDb hA hB hLA hLB
 let E:ℝ:=2*(2:ℝ)^(-beta)*tailMass beta*Da*Db
 have hE:0<E:=by dsimp [E];exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
  (Real.rpow_pos_of_pos (by norm_num) _)) (tailMass_pos beta (by norm_num [beta]))) hDa) hDb
 have hV:∀n x,x∈S→0≤V n x ∧ V n x≤E*powerTail beta n:=by
  intro n x hxS
  exact ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (hA i x hxS).1 (hB (n-i) x hxS).1),
   convolution_decay beta (by norm_num [beta]) (fun i=>A i x) (fun i=>B i x) Da Db hDa hDb
    (fun i=>hA i x hxS) (fun i=>hB i x hxS) n⟩
 have hEll:=uniform_power_tail_limit_bound S V ell beta E hV hConv
 let parent:=fun n:ℕ=>realCoeff (iteratedDeriv 2 (Phi P 0)) n*xCritical^n/powerTail beta n
 have hParent:Tendsto parent atTop (𝓝 k):=by
  simpa only [parent,k,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_ofNat,
   mul_zero,zero_sub,show (-5/2:ℝ)+2-1=(-3/2:ℝ) by ring] using hMarked 2
 have hOut:=uniform_mul_scalar S (fun n x=>V n x/powerTail beta n) ell
  (fun n=>(parent n)⁻¹) k⁻¹ E hE.le hEll hConv (hParent.inv₀ hk.ne')
 have hRight:=hOut.congr_right (g:=fun x=>(∏i,boundaryFactor y₀ (x.1 i))*
    capProductValue P G b (fun _=>1) x.2 xCritical) (by
  intro x _
  dsimp only [ell,a,B,capProductValue]
  field_simp [hk.ne'])
 apply hRight.congr
 exact Eventually.of_forall (fun n x _=>by
  dsimp only [V,A,B,parent]
  have heq:(∑i∈Finset.range (n+1),
    boundaryCoefficient P G 0 2 x.1 i*xCritical^i*
     (PowerSeries.coeff (n-i) (capProductSeries P G b (fun _=>1) x.2)*xCritical^(n-i)))=
     PowerSeries.coeff n (boundarySeries P G 0 2 x.1*capProductSeries P G b (fun _=>1) x.2)*xCritical^n:=by
   simpa only [boundarySeries,PowerSeries.coeff_mk] using
    (critical_coeff_mul (boundarySeries P G 0 2 x.1) (capProductSeries P G b (fun _=>1) x.2) xCritical n).symm
  rw [heq]
  have hp:(powerTail beta n)≠0:=(powerTail_pos beta n).ne'
  by_cases hd:realCoeff (iteratedDeriv 2 (Phi P 0)) n=0
  · simp only [hd,zero_mul,zero_div,inv_zero,mul_zero,div_zero]
  · field_simp [hp,hd,pow_ne_zero n hx.ne'])

end WP.V5.SphereCap
