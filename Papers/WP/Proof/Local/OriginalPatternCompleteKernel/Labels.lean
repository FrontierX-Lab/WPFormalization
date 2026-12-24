import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Source

/-! Genuine original individually-labelled cusp maps, complete genus Euler
family and source Block-p allocations. No asymptotic or source estimate is
assumed; no label-map or genus allocation is discarded. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.PatternComplete
open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus
variable {k:ℕ}(p:SlotPattern k)(g n h a:ℕ)

abbrev GenusIndex:=
 {gen:Fin (Fintype.card (Vertex p))→ℕ //
   gen∈completeGenusFamily (Fintype.card p.Edge) {root p} (fun _=>h) g}

/-- ALL actual cusp label maps on the complete original genus family. -/
def ActualLabels:=
 {z:GenusIndex p g h×(Fin n→Fin (Fintype.card (Vertex p))) //
   cutCuspHistogram z.2 (root p)=a ∧
   ∀v,WP.Stable (z.1.val v) ((skeleton p).degree v+cutCuspHistogram z.2 v)}

/-- The actual fibre of individually-labelled cusp assignments over ONE
complete vertex histogram; it retains n=0 and all zero-count entries. -/
abbrev HistogramLabels (z:VertexAllocation p g n h a):=
 {sigma:Fin n→Fin (Fintype.card (Vertex p)) //
   cutCuspHistogram sigma=vertexHistogram p g h a z}

def vertexOf (z:ActualLabels p g n h a):VertexAllocation p g n h a:=by
 have hg:=(completeGenusFamily_exact (skeleton p) (skeleton_connected p)
   {root p} (fun _=>h) g z.val.1.val).mp z.val.1.property
 refine ⟨(z.val.1.val,fun v=>cutCuspHistogram z.val.2 v),
   hg.1 (root p) (Finset.mem_singleton_self _),z.property.1,hg.2,
   cutCuspHistogram_sum z.val.2,?_⟩
 intro v
 simpa only [Nat.add_comm] using z.property.2 v

def labelsMap (u:Σz:VertexAllocation p g n h a,HistogramLabels p g n h a z):ActualLabels p g n h a:=by
 have hg:(u.1.val.1∈completeGenusFamily (Fintype.card p.Edge) {root p} (fun _=>h) g):=
   (completeGenusFamily_exact (skeleton p) (skeleton_connected p)
     {root p} (fun _=>h) g u.1.val.1).mpr ⟨by
       intro i hi
       have he:i=root p:=Finset.mem_singleton.mp hi
       subst i
       exact u.1.property.1,u.1.property.2.2.1⟩
 refine ⟨(⟨u.1.val.1,hg⟩,u.2.val),?_,?_⟩
 · have he:=congrArg (fun q=>q (root p)) u.2.property
   exact he.trans u.1.property.2.1
 · intro v
   have he:=congrArg (fun q=>q v) u.2.property
   change cutCuspHistogram u.2.val v=u.1.val.2 v at he
   simpa only [he,Nat.add_comm] using u.1.property.2.2.2.2 v

/-- The full genus/label family is genuinely equivalent to original vertex
histograms WITH their actual cusp-labelling fibres. -/
def vertex_label_equiv:
 (Σz:VertexAllocation p g n h a,HistogramLabels p g n h a z)≃ActualLabels p g n h a:=
 Equiv.ofBijective (labelsMap p g n h a) ⟨by
   intro x y he
   obtain ⟨z,sigma⟩:=x
   obtain ⟨w,tau⟩:=y
   have hgen:z.val.1=w.val.1:=congrArg (fun z=>z.val.1.val) he
   have hs:sigma.val=tau.val:=congrArg (fun z=>z.val.2) he
   have hc:z.val.2=w.val.2:=by
     funext v
     have h1:=congrArg (fun q=>q v) sigma.property
     have h2:=congrArg (fun q=>q v) tau.property
     change cutCuspHistogram sigma.val v=z.val.2 v at h1
     change cutCuspHistogram tau.val v=w.val.2 v at h2
     rw [hs] at h1
     exact h1.symm.trans h2
   have hz:z=w:=Subtype.ext (Prod.ext hgen hc)
   subst w
   have ht:sigma=tau:=Subtype.ext hs
   subst tau
   rfl,by
   intro z
   let v:=vertexOf p g n h a z
   have hs:cutCuspHistogram z.val.2=vertexHistogram p g h a v:=by
     apply Finsupp.ext
     intro i
     rfl
   refine ⟨⟨v,⟨z.val.2,hs⟩⟩,?_⟩
   apply Subtype.ext
   apply Prod.ext
   · apply Subtype.ext
     rfl
   · rfl⟩

/-- The promised exact dependent reindex: every original Block-p allocation
with its original label-map fibre occurs once in the complete true kernel. -/
def exterior_labelled_equiv (hr:WP.Stable h (a+k)):
 (ΣE:ExteriorAllocation p g n h a,
   HistogramLabels p g n h a ((exteriorAllocationEquiv p g n h a hr).symm E))≃
 ActualLabels p g n h a:=
 (Equiv.sigmaCongrLeft' (exteriorAllocationEquiv p g n h a hr)).symm.trans
   (vertex_label_equiv p g n h a)

end WP.V5.PatternComplete
