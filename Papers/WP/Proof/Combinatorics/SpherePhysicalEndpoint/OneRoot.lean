import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.Model

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.SpherePhysical
open Set Filter WP WP.External WP.Critical WP.V5.Stage1
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ProfilePower
open WP.V5.SphereRoots WP.V5.SphereInherited WP.V5.Local.SphereFamily

/-- COMPLETE original one-root sphere kernel, with every labelled cusp
allocation and physical boundary retained, tends to SAME criticalModel. -/
theorem actual_sphere_one_root_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hc:U.card=1)
 (h d:Fin q→ℕ)(hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (jointKernel P G S U h d 0 n x/cuspVolume G 0 n)/(n:ℝ)^U.card)
  (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 have hU:U.Nonempty:=Finset.card_pos.mp (show 0<U.card by omega)
 have hRoots:=sphere_one_root_candidates S hS U hc h hZero hEuler hCover
 let b:ℕ:=(Finset.univ\U).card
 let V:Fin b→Fin q:=fun j=>(outsideEnum U j).val
 have hDegree:∀j:Fin b,S.degree (V j)=1:=by
  intro j
  have hj:V j∈leadingCandidates S U h:=by rw [hRoots];exact (outsideEnum U j).property
  exact (candidate_root_degree S hS U hU h hCover (V j) hj).trans hc
 let L:=fun (x:Fin r→ℝ)(j:Fin b)(_:Fin 1)=>physicalLengths S x (V j) ⟨0,by rw [hDegree j];omega⟩
 let ell:=fun x:Fin r→ℝ=>xCritical^(((∑i∈U,d i):ℤ)-1)*
  (∑i:Fin b,(∏t,boundaryFactor y₀ (L x i t))*
    (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L x j) xCritical))
 have hSeries:∀x:Fin r→ℝ,
  (∏v∈Finset.univ\U,boundarySeries P G 0 (S.degree v) (physicalLengths S x v))=
   ∏j:Fin b,boundarySeries P G 0 1 (L x j):=by
  intro x
  rw [←prod_outside]
  apply Finset.prod_congr rfl
  intro j _
  exact boundary_series_one_slot P G _ (hDegree j) _
 have ht:TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
   PowerSeries.coeff (n-∑i∈U,d i) (∏j:Fin b,boundarySeries P G 0 1 (L x j))/
    realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)) ell atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
  intro A hA
  filter_upwards [(actual_shifted_sphere_product_uniform P G (∑i∈U,d i) b L0 hL0) A hA] with n hn
  intro x hx
  simpa only [ell,Nat.cast_sum] using hn (L x) (fun _ _=>hx _)
 have hMul:=uniform_mul_actual_root_volume P G S U h d hRoot L0 hL0 _ ell ht
 have hModel:∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) L0)→
  ((2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*ell x=
   criticalModel P G S U h d x:=by
  intro x hx
  rw [critical_model_original_endpoint_sum P G S hS U hU h d L0 hL0 x hx,hRoots]
  congr 1
  dsimp only [ell]
  rw [Finset.mul_sum,←sum_outside]
  apply Finset.sum_congr rfl
  intro i _
  have hProd:(∏v∈(Finset.univ\U).erase (V i),
    singleBoundaryValue P G 0 (S.degree v) (physicalLengths S x v) xCritical)=
    ∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L x j) xCritical:=by
   rw [←prod_outside_erase U _ i]
   apply Finset.prod_congr rfl
   intro j _
   exact boundary_value_one_slot P G _ (hDegree j) _ xCritical
  have hProfile:(∏j,boundaryFactor y₀ (physicalLengths S x (V i) j))=
    ∏j:Fin 1,boundaryFactor y₀ (L x i j):=by
   rw [boundary_profile_one_slot _ (hDegree i),Fin.prod_univ_one]
  change xCritical^(((∑i∈U,d i):ℤ)-1)*_=_
  rw [hProd,hProfile,hDegree i]
  ring
 have hFinal:=hMul.congr_right (g:=criticalModel P G S U h d) hModel
 apply hFinal.congr
 filter_upwards [eventually_ge_atTop (max (∑i∈U,d i) 3)] with n hLarge
 intro x hx
 dsimp only
 rw [actual_sphere_physical_identity P G S hS U (by omega) h d hZero hEuler hRoot n
  ((le_max_right _ _).trans hLarge) ((le_max_left _ _).trans hLarge) x (fun e=>(hx e).1),
  hc,Nat.sub_self,pow_zero,div_one,hSeries]

end WP.V5.SpherePhysical
