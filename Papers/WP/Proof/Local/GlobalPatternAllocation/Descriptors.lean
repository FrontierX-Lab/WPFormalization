import Papers.WP.Proof.Local.GlobalPatternAllocation.Roots

/-! Stable/Euler/connected source data of EVERY original complete nominal
allocation in EVERY actual physical edge order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.GlobalAllocation
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.CutEdgeReindex WP.V5.SlotMatching WP.V5.PatternKernel WP.V5.MatchingNormalization
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses

/-- Edge names change the coordinate order, never the actual connectivity. -/
theorem edge_pullback_connected {n r s:ℕ}(D:MulticurveCutData n r)(e:Fin s≃Fin r)
 (hc:D.ConnectedWithin Finset.univ) :
 (edgePullback D e).ConnectedWithin Finset.univ := by
 refine ⟨hc.1,?_⟩
 intro a ha b hb
 apply Relation.ReflTransGen.mono ?_ a b (hc.2 a ha b hb)
 intro u v h
 obtain ⟨hu,hv,i,h|h⟩:=h
 · refine ⟨hu,hv,e.symm i,Or.inl ?_⟩
   simpa only [edgePullback,Equiv.apply_symm_apply] using h
 · refine ⟨hu,hv,e.symm i,Or.inr ?_⟩
   simpa only [edgePullback,Equiv.apply_symm_apply] using h

variable {n r k:ℕ}(p:SlotPattern k)(g h0:ℕ)
 (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))
 (e:Fin r≃Fin (Fintype.card p.Edge))

theorem allocated_descriptor_connected :
 (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e).ConnectedWithin Finset.univ :=
 edge_pullback_connected _ e (skeleton_connected p)

theorem allocated_descriptor_stable :
 ∀v,WP.Stable ((edgePullback ((skeleton p).cutData z.val.1 z.val.2) e).genus v)
   ((edgePullback ((skeleton p).cutData z.val.1 z.val.2) e).boundaryCount v) :=
 edgePullback_stable _ e (Finset.mem_filter.mp z.property).2

/-- Exact Euler with the physical edge count; no exterior genus range
or desired complexity bound is added to the complete allocation family. -/
theorem allocated_descriptor_euler :
 (∑v:Fin (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e).components,
   (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e).genus v)+r+1=
   g+(edgePullback ((skeleton p).cutData z.val.1 z.val.2) e).components := by
 have hz:=(Finset.mem_product.mp (Finset.mem_filter.mp z.property).1).1
 have he:=((completeGenusFamily_exact (skeleton p) (skeleton_connected p)
   {root p} (fun _=>h0) g z.val.1).mp hz).2
 have hc:=Fintype.card_congr e
 simp only [Fintype.card_fin] at hc
 change (∑v:Fin (Fintype.card (Vertex p)),z.val.1 v)+r+1=g+Fintype.card (Vertex p)
 omega

end WP.V5.GlobalAllocation
