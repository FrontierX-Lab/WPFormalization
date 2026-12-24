import Papers.WP.Proof.Local.ActualCompleteKernelMean.Borel

/-! The actual FULL native limit applied to the original Block-p graph.
Connectivity, root stability and incidence are proved from that graph. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompleteMean
open WP.External WP.Critical WP.V5.Local WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{k:ℕ}(p:SlotPattern k)

/-- Complete actual genus and all original cusp allocations, on independent
positive edge lengths. No numerical convergence conclusion is a premise. -/
theorem original_numeric_kernel_uniform (h a:ℕ)(st:WP.Stable h (a+k))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))(W:ℝ)(hW:0≤W):
 TendstoUniformlyOn
  (fun (m:ℕ) (y:PositiveLengths (Fintype.card p.Edge))=>
   (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m) y.val/
    cuspVolume G (gs m) (ns m))/(ns m:ℝ))
  (fun y=>fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val)
  atTop (physicalBox (Fintype.card p.Edge) W):=by
 have hRoot:∀i∈({root p}:Finset _),WP.Stable h ((skeleton p).degree i+a):=by
  intro i hi
  have hi':i=root p:=Finset.mem_singleton.mp hi
  subst i
  simpa only [WP.V5.GlobalAllocation.source_root_degree,Nat.add_comm] using st
 have hCover:∀e:Fin (Fintype.card p.Edge),
  (skeleton p).edgeVertex (e,0)∈({root p}:Finset _) ∨
   (skeleton p).edgeVertex (e,1)∈({root p}:Finset _):=by
  intro e
  obtain ⟨b,hb⟩:=skeleton_star p e
  fin_cases b
  · exact Or.inl (Finset.mem_singleton.mpr hb)
  · exact Or.inr (Finset.mem_singleton.mpr hb)
 have ht:=actual_complete_kernel_fixed_density_uniform P G (skeleton p) (skeleton_connected p)
  {root p} (Or.inl (Finset.card_singleton _)) (fun _=>h) (fun _=>a) hRoot hCover
  gs ns hg lam hlam hd W hW
 have hsub:physicalBox (Fintype.card p.Edge) W⊆
  (Subtype.val:PositiveLengths (Fintype.card p.Edge)→(Fin (Fintype.card p.Edge)→ℝ))⁻¹'
   {x|∀e,x e∈Icc (0:ℝ) W}:=by
  intro y hy e
  exact ⟨(y.property e).le,hy e⟩
 have hc:=(ht.comp (Subtype.val:PositiveLengths (Fintype.card p.Edge)→_)).mono hsub
 simpa only [Function.comp_def,Finset.card_singleton,pow_one] using hc

/-- The limiting full kernel is genuinely Borel. It is the pointwise limit
of the actual measurable kernels; no measurable model or selector is assumed. -/
theorem measurable_original_fixedModel (h a:ℕ)(st:WP.Stable h (a+k))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)):
 Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
  fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val):=by
 apply measurable_of_tendsto_metrizable
  (fun m=>(measurable_jointKernel (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m)).div_const _ |>.div_const _)
 apply tendsto_pi_nhds.mpr
 intro y
 let W:=∑e,y.val e
 have hW:0≤W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
 have hy:y∈physicalBox (Fintype.card p.Edge) W:=by
  intro e
  exact Finset.single_le_sum (fun i _=>(y.property i).le) (Finset.mem_univ e)
 exact (original_numeric_kernel_uniform p h a st gs ns hg lam hlam hd W hW).tendsto_at hy

end WP.V5.CompleteMean
