import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.Transport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical
universe u v
namespace WP.V5.SpherePhysical
open Set WP WP.External WP.Critical WP.V5.Stage1
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph WP.V5.Local.SphereFamily

lemma prod_outside_erase {M:Type*}[CommMonoid M]{q:ℕ}(U:Finset (Fin q))
 (f:Fin q→M)(i:Fin (Finset.univ\U).card):
 (∏j∈Finset.univ.erase i,f (outsideEnum U j).val)=
  ∏v∈(Finset.univ\U).erase (outsideEnum U i).val,f v:=by
 apply Finset.prod_bij (fun j _=>(outsideEnum U j).val)
 · intro j hj
   apply Finset.mem_erase.mpr
   refine ⟨?_,(outsideEnum U j).property⟩
   intro he
   have hh:(outsideEnum U j)=(outsideEnum U i):=Subtype.ext he
   exact (Finset.mem_erase.mp hj).1 ((outsideEnum U).injective hh)
 · intro j _ k _ he
   exact (outsideEnum U).injective (Subtype.ext he)
 · intro v hv
   let j:Fin (Finset.univ\U).card:=(outsideEnum U).symm ⟨v,(Finset.mem_erase.mp hv).2⟩
   have hj:(outsideEnum U j).val=v:=congrArg Subtype.val ((outsideEnum U).apply_symm_apply _)
   refine ⟨j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,hj⟩
   intro he
   rw [he] at hj
   exact (Finset.mem_erase.mp hv).1 hj.symm
 · intro _ _
   rfl

/-- The actual critical cap product at a candidate is exactly the product
over ALL original exterior vertices except that root. -/
theorem critical_candidate_cap_original_product (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)
 (h:Fin q→ℕ)(root:Fin q)(hr:root∈leadingCandidates S U h)
 (L0:ℝ)(hL0:0≤L0)(x:Fin r→ℝ)(hx:∀e,x e∈Icc (0:ℝ) L0):
 capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x) xCritical=
  ∏v∈(Finset.univ\U).erase root,singleBoundaryValue P G 0 (S.degree v) (physicalLengths S x v) xCritical:=by
 have hp:=candidate_cap_degrees_one S hS U hU h root hr
 rw [actual_cap_critical_value_product P G (capVertices U root).card (capDegrees S U root)
  (fun i=>by rw [hp i]) (fun i=>by rw [hp i];norm_num) L0 hL0 (capLengths S U root x)
  (fun _ _=>hx _)]
 exact CarrierFamily.prod_dataOn S.emptyCuspData (capVertices U root)
  (fun v=>singleBoundaryValue P G 0 (S.degree v) (physicalLengths S x v) xCritical)

/-- The SAME existing criticalModel is a literal once-only original-root
endpoint sum with original physical cap values. -/
theorem critical_model_original_endpoint_sum (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)
 (h d:Fin q→ℕ)(L0:ℝ)(hL0:0≤L0)(x:Fin r→ℝ)(hx:∀e,x e∈Icc (0:ℝ) L0):
 criticalModel P G S U h d x=
 ((2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*
  (∑root∈leadingCandidates S U h,xCritical^(((∑i∈U,d i):ℤ)-(S.degree root:ℤ))*
   (∏i,boundaryFactor y₀ (physicalLengths S x root i))*
   (∏v∈(Finset.univ\U).erase root,singleBoundaryValue P G 0 (S.degree v) (physicalLengths S x v) xCritical)):=by
 unfold criticalModel
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro root hr
 rw [critical_candidate_cap_original_product P G S hS U hU h root hr L0 hL0 x hx]
 dsimp only [criticalAmplitude]
 ring

end WP.V5.SpherePhysical
