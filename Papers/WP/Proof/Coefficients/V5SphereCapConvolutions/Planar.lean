import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Products

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.SphereCap
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails
open WP.V5.Stage1.CapProductTails

/-- The FULL first sphere convolution identity: each of the finitely many
actual K1 factors can be the large component, exactly once. The empty
family is also correct. Uniformity includes every zero-boundary face. -/
theorem actual_sphere_cap_product_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(b:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn
  (fun n:ℕ=>fun L:Fin b→Fin 1→ℝ=>
   PowerSeries.coeff n (∏i,boundarySeries P G 0 1 (L i))/
     realCoeff (iteratedDeriv 1 (Phi P 0)) n)
  (fun L=>∑i:Fin b,(∏t,boundaryFactor y₀ (L i t))*
    (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L j) xCritical))
  atTop {L|∀i j,L i j∈Icc (0:ℝ) L0}:=by
 let S:Set (Fin b→Fin 1→ℝ):={L|∀i j,L i j∈Icc (0:ℝ) L0}
 let beta:ℝ:=(-5/2:ℝ)
 let F:=fun (L:Fin b→Fin 1→ℝ)(i:Fin b)=>PowerSeries.rescale xCritical
  (boundarySeries P G 0 1 (L i))
 obtain ⟨C,hC,hMarked,hTail⟩:=actual_boundary_critical_tail_uniform P G 0
 let k:ℝ:=C/xCritical
 have hx:0<xCritical:=Analysis.xCritical_pos_parameter
 have hk:0<k:=div_pos hC hx
 let a:=fun (i:Fin b)(L:Fin b→Fin 1→ℝ)=>k*(∏t,boundaryFactor y₀ (L i t))
 obtain ⟨D,hD,hBound⟩:=bounded_boundary_critical_coefficients P G 0 1 le_rfl L0 hL0
 have hF:∀i∈(Finset.univ:Finset (Fin b)),∃D:ℝ,0<D ∧∀L∈S,∀n,
  0≤PowerSeries.coeff n (F L i) ∧ PowerSeries.coeff n (F L i)≤D*powerTail beta n:=by
  intro i _
  refine ⟨D,hD,?_⟩
  intro L hL n
  simpa only [F,PowerSeries.coeff_rescale,boundarySeries,PowerSeries.coeff_mk,mul_comm,
   beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,zero_sub,
   add_sub_cancel_right] using hBound (L i) (hL i) n
 have hLim:∀i∈(Finset.univ:Finset (Fin b)),TendstoUniformlyOn
   (fun n L=>PowerSeries.coeff n (F L i)/powerTail beta n) (a i) atTop S:=by
  intro i _ U hU
  have hh:=(hTail 1 le_rfl L0 hL0) U hU
  filter_upwards [hh] with n hn
  intro L hL
  simpa only [F,PowerSeries.coeff_rescale,boundarySeries,PowerSeries.coeff_mk,mul_comm,
   a,k,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,mul_zero,zero_mul,zero_sub,
   add_sub_cancel_right,pow_one] using hn (L i) (hL i)
 let ell:=fun L:Fin b→Fin 1→ℝ=>∑i:Fin b,a i L*(∏j∈Finset.univ.erase i,
  ∑'n:ℕ,PowerSeries.coeff n (F L j))
 have hProd:TendstoUniformlyOn (fun n L=>PowerSeries.coeff n (∏i,F L i)/powerTail beta n)
   ell atTop S:=finite_product_tail_uniform S Finset.univ beta (by norm_num [beta]) F a hF hLim
 obtain ⟨E,hE,hEBound⟩:=product_decay_on S Finset.univ beta (by norm_num [beta]) F hF
 have hEll:=uniform_power_tail_limit_bound S (fun n L=>PowerSeries.coeff n (∏i,F L i))
  ell beta E (fun n L hL=>hEBound L hL n) hProd
 let parent:=fun n:ℕ=>realCoeff (iteratedDeriv 1 (Phi P 0)) n*xCritical^n/powerTail beta n
 have hParent:Tendsto parent atTop (𝓝 k):=by
  simpa only [parent,k,beta,powerTail,Real.rpow_eq_pow,Nat.cast_zero,Nat.cast_one,
   mul_zero,zero_sub,add_sub_cancel_right,pow_one] using hMarked 1
 have hOut:=uniform_mul_scalar S (fun n L=>PowerSeries.coeff n (∏i,F L i)/powerTail beta n)
  ell (fun n=>(parent n)⁻¹) k⁻¹ E hE.le hEll hProd (hParent.inv₀ hk.ne')
 have hValue:∀L i,(∑'n:ℕ,PowerSeries.coeff n (F L i))=
   singleBoundaryValue P G 0 1 (L i) xCritical:=by
  intro L i
  simp only [F,PowerSeries.coeff_rescale,boundarySeries,PowerSeries.coeff_mk,
   singleBoundaryValue,mul_comm]
 have hRight:=hOut.congr_right (g:=fun L=>∑i:Fin b,(∏t,boundaryFactor y₀ (L i t))*
    (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L j) xCritical)) (by
  intro L _
  dsimp only [ell]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hValue,a]
  field_simp [hk.ne'])
 apply hRight.congr
 exact Eventually.of_forall (fun n L _=>by
  have hSeries:(∏i,F L i)=PowerSeries.rescale xCritical (∏i,boundarySeries P G 0 1 (L i)):=by
   dsimp only [F]
   rw [map_prod]
  dsimp only
  rw [hSeries,PowerSeries.coeff_rescale]
  dsimp only [parent]
  have hp:(powerTail beta n)≠0:=(powerTail_pos beta n).ne'
  by_cases hd:realCoeff (iteratedDeriv 1 (Phi P 0)) n=0
  · simp only [hd,zero_mul,zero_div,inv_zero,mul_zero,div_zero]
  · field_simp [hp,hd,pow_ne_zero n hx.ne'])

end WP.V5.SphereCap
