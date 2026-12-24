import Papers.WP.Proof.Local.ExteriorAllocation.Complete
import Papers.WP.Proof.Local.GlobalPatternAllocation.Properties

/-! Exact labelled-cusp fibres of the ORIGINAL complete assignments.
The histogram is computed from each original cusp map, never assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.SourceLabels
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.Critical
open WP.V5.ExteriorSource WP.V5.GlobalAllocation WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses
variable {n k:ℕ}(p:SlotPattern k)(g h0 a:ℕ)

/-- The original complete assignments having exactly the prescribed root
cusp count, with every individual ambient cusp label still present. -/
def RootCuspAssignments :=
 {z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n) //
   cutCuspHistogram z.val.2 (root p)=a}

instance rootCuspAssignmentsFintype : Fintype (RootCuspAssignments p g h0 a (n:=n)) :=
 inferInstanceAs (Fintype {z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n) //
   cutCuspHistogram z.val.2 (root p)=a})

/-- Every original cusp map over its actually computed full histogram. -/
def LabelledVertexAllocation :=
 Σz:VertexAllocation p g n h0 a,
   {sigma:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram sigma=vertexHistogram p g h0 a z}

/-- No choices are used: the same full genus function and original cusp
map are simply regarded as an original complete assignment. -/
def labelledToAssignments (z:LabelledVertexAllocation p g h0 a (n:=n)) :
 RootCuspAssignments p g h0 a (n:=n) := by
 refine ⟨⟨(z.1.val.1,z.2.val),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩⟩,?_⟩
 · apply (completeGenusFamily_exact (skeleton p) (skeleton_connected p)
     {root p} (fun _=>h0) g z.1.val.1).mpr
   refine ⟨?_,z.1.property.2.2.1⟩
   intro i hi
   have he:i=root p:=Finset.mem_singleton.mp hi
   subst i
   exact z.1.property.1
 · exact label_stable p z.1.val.1 (vertexHistogram p g h0 a z.1)
     (vertexStable p g h0 a z.1) z.2
 · have h:=congrArg (fun q=>q (root p)) z.2.property
   exact h.trans z.1.property.2.1

/-- The original genus and each original cusp label are retained. -/
theorem labelledToAssignments_injective :
 Function.Injective (labelledToAssignments p g h0 a (n:=n)) := by
 intro z w h
 have hg:z.1.val.1=w.1.val.1:=congrArg (fun z=>z.val.val.1) h
 have hs:z.2.val=w.2.val:=congrArg (fun z=>z.val.val.2) h
 apply Sigma.subtype_ext ?_ hs
 apply Subtype.ext
 apply Prod.ext hg
 funext v
 have hz:cutCuspHistogram z.2.val v=z.1.val.2 v:=congrArg (fun q=>q v) z.2.property
 have hw:cutCuspHistogram w.2.val v=w.1.val.2 v:=congrArg (fun q=>q v) w.2.property
 rw [hs] at hz
 exact hz.symm.trans hw

/-- Every original complete assignment supplies its OWN full histogram.
Neither realizability nor a cusp-count choice is a new hypothesis. -/
theorem labelledToAssignments_surjective :
 Function.Surjective (labelledToAssignments p g h0 a (n:=n)) := by
 intro z
 have hst:∀v,WP.Stable (((skeleton p).cutData z.val.val.1 z.val.val.2).genus v)
     (((skeleton p).cutData z.val.val.1 z.val.val.2).boundaryCount v):=
   (Finset.mem_filter.mp z.val.property).2
 have hCG:= (Finset.mem_product.mp (Finset.mem_filter.mp z.val.property).1).1
 have he:=(completeGenusFamily_exact (skeleton p) (skeleton_connected p)
   {root p} (fun _=>h0) g z.val.val.1).mp hCG
 let V:VertexAllocation p g n h0 a:=⟨(z.val.val.1,fun v=>cutCuspHistogram z.val.val.2 v),
   he.1 (root p) (Finset.mem_singleton_self _),z.property,he.2,
   cutCuspHistogram_sum z.val.val.2,by
     intro v
     have h:=(WP.V5.Stage1.SkeletonSeries.stable_iff (skeleton p) z.val.val.1 z.val.val.2 v).mp (hst v)
     simpa only [Nat.add_comm] using h⟩
 have hs:cutCuspHistogram z.val.val.2=vertexHistogram p g h0 a V:=by
   apply Finsupp.ext
   intro v
   rfl
 refine ⟨⟨V,⟨z.val.val.2,hs⟩⟩,?_⟩
 apply Subtype.ext
 apply Subtype.ext
 rfl

/-- Genuine two-sided source index correspondence, n=0 included. -/
def labelledAssignmentEquiv :
 LabelledVertexAllocation p g h0 a (n:=n)≃RootCuspAssignments p g h0 a (n:=n) :=
 Equiv.ofBijective (labelledToAssignments p g h0 a)
   ⟨labelledToAssignments_injective p g h0 a,labelledToAssignments_surjective p g h0 a⟩

end WP.V5.SourceLabels
