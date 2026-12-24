import Papers.WP.Proof.Coefficients.V5SphereInherited.Bounds

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.SphereInherited
open Set Filter WP WP.External
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.FixedGenusParent WP.V5.SphereCap

/-- First FULL sphere endpoint formula at the ORIGINAL inherited-cusp
extraction n-a and actual parent Phi_0'(n-1). The finite endpoint SUM is
retained, uniformly on all physical lengths, including zero faces. -/
theorem actual_shifted_sphere_product_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (a b:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun L:Fin b→Fin 1→ℝ=>
  PowerSeries.coeff (n-a) (∏i,boundarySeries P G 0 1 (L i))/
   realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1))
  (fun L=>xCritical^((a:ℤ)-1)*
   (∑i:Fin b,(∏t,boundaryFactor y₀ (L i t))*
    (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L j) xCritical)))
  atTop {L|∀i j,L i j∈Icc (0:ℝ) L0}:=by
 let S:Set (Fin b→Fin 1→ℝ):={L|∀i j,L i j∈Icc (0:ℝ) L0}
 let ell:=fun L:Fin b→Fin 1→ℝ=>∑i:Fin b,(∏t,boundaryFactor y₀ (L i t))*
   (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L j) xCritical)
 have hShift:TendstoUniformlyOn (fun n:ℕ=>fun L:Fin b→Fin 1→ℝ=>
  PowerSeries.coeff (n-a) (∏i,boundarySeries P G 0 1 (L i))/
   realCoeff (iteratedDeriv 1 (Phi P 0)) (n-a)) ell atTop S:=by
  intro U hU
  exact (tendsto_sub_atTop_nat a).eventually ((actual_sphere_cap_product_uniform P G b L0 hL0) U hU)
 have hRatio:Tendsto (fun n:ℕ=>realCoeff (iteratedDeriv 1 (Phi P 0)) (n-a)/
  realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) atTop (𝓝 (xCritical^((a:ℤ)-1))):=by
  simpa only [Nat.sub_self,pow_zero,div_one,Nat.cast_one] using
   actual_fixed_genus_marked_parent_ratio P G 0 a 1 le_rfl
 obtain ⟨D,hD,hEll⟩:=sphere_product_endpoint_box_bound P G b L0 hL0
 have ht:=uniform_mul_scalar S _ ell _ (xCritical^((a:ℤ)-1)) D hD hEll hShift hRatio
 have hr:=ht.congr_right (g:=fun L=>xCritical^((a:ℤ)-1)*ell L) (fun _ _=>mul_comm _ _)
 apply hr.congr
 filter_upwards [actual_shifted_marked_eventually_positive P G 0 a 1] with n hn
 intro L _
 dsimp only
 exact div_mul_div_cancel₀ hn.ne'

/-- Second FULL sphere endpoint formula at n-a, normalized by the SAME
actual parent Phi_0'(n-1) and n. The unique K2 endpoint and ANY finite
K1 family remain literal, including an empty family. -/
theorem actual_shifted_sphere_mixed_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (a b:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ)=>
  PowerSeries.coeff (n-a) (boundarySeries P G 0 2 x.1*capProductSeries P G b (fun _=>1) x.2)/
   realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)/(n:ℝ))
  (fun x=>xCritical^((a:ℤ)-2)*(∏i,boundaryFactor y₀ (x.1 i))*
   capProductValue P G b (fun _=>1) x.2 xCritical)
  atTop {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}:=by
 let S:Set ((Fin 2→ℝ)×(Fin b→Fin 1→ℝ)):=
  {x| (∀i,x.1 i∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}
 let ell:=fun x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ)=>
  (∏i,boundaryFactor y₀ (x.1 i))*capProductValue P G b (fun _=>1) x.2 xCritical
 have hShift:TendstoUniformlyOn (fun n:ℕ=>fun x:(Fin 2→ℝ)×(Fin b→Fin 1→ℝ)=>
  PowerSeries.coeff (n-a) (boundarySeries P G 0 2 x.1*capProductSeries P G b (fun _=>1) x.2)/
   realCoeff (iteratedDeriv 2 (Phi P 0)) (n-a)) ell atTop S:=by
  intro U hU
  exact (tendsto_sub_atTop_nat a).eventually ((actual_sphere_mixed_cap_uniform P G b L0 hL0) U hU)
 have hRatio:Tendsto (fun n:ℕ=>realCoeff (iteratedDeriv 2 (Phi P 0)) (n-a)/
  realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)/(n:ℝ)) atTop (𝓝 (xCritical^((a:ℤ)-2))):=by
  simpa only [show 2-1=1 from rfl,pow_one,Nat.cast_ofNat] using
   actual_fixed_genus_marked_parent_ratio P G 0 a 2 (by norm_num)
 obtain ⟨D,hD,hEll⟩:=sphere_mixed_endpoint_box_bound P G b L0 hL0
 have ht:=uniform_mul_scalar S _ ell _ (xCritical^((a:ℤ)-2)) D hD hEll hShift hRatio
 have hr:=ht.congr_right (g:=fun x=>xCritical^((a:ℤ)-2)*(∏i,boundaryFactor y₀ (x.1 i))*
   capProductValue P G b (fun _=>1) x.2 xCritical) (fun _ _=>by dsimp only [ell];ring)
 apply hr.congr
 filter_upwards [actual_shifted_marked_eventually_positive P G 0 a 2] with n hn
 intro x _
 dsimp only
 rw [←mul_div_assoc,div_mul_div_cancel₀ hn.ne']

end WP.V5.SphereInherited
