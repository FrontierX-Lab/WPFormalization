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
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ProfilePower WP.V5.SphereRoots WP.V5.SphereInherited WP.V5.Local.SphereFamily

lemma boundary_series_two_slots (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (p:ℕ)(hp:p=2)(L:Fin p→ℝ):
 boundarySeries P G 0 p L=boundarySeries P G 0 2 (fun i=>L (Fin.cast hp.symm i)):=by
 subst p
 rfl

lemma boundary_profile_two_slots (p:ℕ)(hp:p=2)(L:Fin p→ℝ):
 (∏i,boundaryFactor y₀ (L i))=∏i:Fin 2,boundaryFactor y₀ (L (Fin.cast hp.symm i)):=by
 subst p
 rfl

/-- COMPLETE original two-root sphere kernel with no internal seam has
the SAME criticalModel limit. The unique degree-two physical endpoint is
produced from the original graph, never assumed as a chosen root. -/
theorem actual_sphere_two_root_no_seam_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hc:U.card=2)
 (h d:Fin q→ℕ)(hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (hSigma:(S.emptyCuspData.internalEdges U).card=0)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (jointKernel P G S U h d 0 n x/cuspVolume G 0 n)/(n:ℝ)^U.card)
  (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 have hU:U.Nonempty:=Finset.card_pos.mp (show 0<U.card by omega)
 obtain ⟨root,hRoots⟩:=Finset.card_eq_one.mp
  (sphere_two_root_candidates S hS U hc h hZero hEuler hCover hSigma).2
 have hr:root∈leadingCandidates S U h:=by rw [hRoots];exact Finset.mem_singleton_self _
 have hDegree:S.degree root=2:=(candidate_root_degree S hS U hU h hCover root hr).trans hc
 have hp:=candidate_cap_degrees_one S hS U hU h root hr
 let b:ℕ:=(capVertices U root).card
 let R:=fun (x:Fin r→ℝ)(i:Fin 2)=>physicalLengths S x root (Fin.cast hDegree.symm i)
 let L:=fun (x:Fin r→ℝ)(j:Fin b)(_:Fin 1)=>capLengths S U root x j ⟨0,by rw [hp j];omega⟩
 have hCapSeries:∀x:Fin r→ℝ,
  capProductSeries P G b (capDegrees S U root) (capLengths S U root x)=
   capProductSeries P G b (fun _=>1) (L x):=by
  intro x
  unfold capProductSeries
  apply Finset.prod_congr rfl
  intro j _
  exact boundary_series_one_slot P G _ (hp j) _
 have hSeries:∀x:Fin r→ℝ,
  (∏v∈Finset.univ\U,boundarySeries P G 0 (S.degree v) (physicalLengths S x v))=
   boundarySeries P G 0 2 (R x)*capProductSeries P G b (fun _=>1) (L x):=by
  intro x
  have hh:=candidate_series_cap_root P G S U root (candidate_outside S U h root hr) 0 x
  simp only [candidateSeries,parentGenus,ite_self] at hh
  rw [hh,hCapSeries,boundary_series_two_slots P G _ hDegree]
  exact mul_comm _ _
 let ell:=fun x:Fin r→ℝ=>xCritical^(((∑i∈U,d i):ℤ)-2)*
  (∏i,boundaryFactor y₀ (R x i))*capProductValue P G b (fun _=>1) (L x) xCritical
 have ht:TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
   PowerSeries.coeff (n-∑i∈U,d i)
    (boundarySeries P G 0 2 (R x)*capProductSeries P G b (fun _=>1) (L x))/
    realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)/(n:ℝ)) ell atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
  intro A hA
  filter_upwards [(actual_shifted_sphere_mixed_uniform P G (∑i∈U,d i) b L0 hL0) A hA] with n hn
  intro x hx
  simpa only [ell,Nat.cast_sum] using hn (R x,L x) ⟨fun _=>hx _,fun _ _=>hx _⟩
 have hMul:=uniform_mul_actual_root_volume P G S U h d hRoot L0 hL0 _ ell ht
 have hModel:∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) L0)→
  ((2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*ell x=
   criticalModel P G S U h d x:=by
  intro x _
  have hCap:capProductValue P G b (capDegrees S U root) (capLengths S U root x) xCritical=
   capProductValue P G b (fun _=>1) (L x) xCritical:=by
   unfold capProductValue
   rw [hCapSeries]
  have hProfile:(∏i,boundaryFactor y₀ (physicalLengths S x root i))=
   ∏i:Fin 2,boundaryFactor y₀ (R x i):=boundary_profile_two_slots _ hDegree _
  rw [criticalModel,hRoots,Finset.sum_singleton]
  dsimp only [criticalAmplitude]
  rw [hCap,hProfile,hDegree]
  dsimp only [ell]
  ring
 have hFinal:=hMul.congr_right (g:=criticalModel P G S U h d) hModel
 apply hFinal.congr
 filter_upwards [eventually_ge_atTop (max (∑i∈U,d i) 3)] with n hLarge
 intro x hx
 dsimp only
 rw [actual_sphere_physical_identity P G S hS U (by omega) h d hZero hEuler hRoot n
  ((le_max_right _ _).trans hLarge) ((le_max_left _ _).trans hLarge) x (fun e=>(hx e).1),
  hc,show 2-1=1 from rfl,pow_one,hSeries]

end WP.V5.SpherePhysical
