import Papers.WP.Proof.Local.ExteriorAllocation.Constraints
import Papers.WP.Proof.Combinatorics.RootedGenus.Complete

/-! Two-sided correspondence to the exact exterior (g_i,a_i) index of
W.7, with finiteness DERIVED from the original constraints. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical BigOperators
namespace WP.V5.ExteriorSource
open WP.V5.Local WP.V5.SourceSlotRealization WP.Critical WP.External
open WP.V5.Stage1.RootedGenus
variable {k:ℕ}(p:SlotPattern k)(g n h0 a:ℕ)

/-- Same original full vertex genus/cusp functions and exact conservation. -/
def VertexAllocation :=
 {z:(Fin (Fintype.card (Vertex p))→ℕ)×(Fin (Fintype.card (Vertex p))→ℕ) //
   z.1 (root p)=h0 ∧z.2 (root p)=a ∧
   (∑v,z.1 v)+Fintype.card p.Edge+1=g+Fintype.card (Vertex p) ∧
   (∑v,z.2 v)=n ∧∀v,WP.Stable (z.1 v) (z.2 v+(skeleton p).degree v)}

/-- The original source's unbounded-natural exterior genera/cusps,
with EXACT cusp, SIGNED genus and stable-block constraints. -/
def ExteriorAllocation :=
 {z:(Block p→ℕ)×(Block p→ℕ) //p.AdmissibleAllocation g n h0 a z.1 z.2}

/-- Finiteness is proved using the existing COMPLETE natural-genus
family and the actual cusp sum. No source quantifier is truncated. -/
instance finiteVertexAllocation : Finite (VertexAllocation p g n h0 a) := by
 let encode (z:VertexAllocation p g n h0 a):
   (completeGenusFamily (Fintype.card p.Edge) {root p} (fun _=>h0) g)×
     (Fin (Fintype.card (Vertex p))→Fin (n+1)):=
   (⟨z.val.1,(completeGenusFamily_exact (skeleton p) (skeleton_connected p)
      {root p} (fun _=>h0) g z.val.1).mpr ⟨by
        intro i hi
        have he:i=root p:=Finset.mem_singleton.mp hi
        subst i
        exact z.property.1,z.property.2.2.1⟩⟩,
    fun v=>⟨z.val.2 v,Nat.lt_succ_of_le (by
      have h:=Finset.single_le_sum (f:=z.val.2) (fun i _hi=>Nat.zero_le (z.val.2 i))
        (Finset.mem_univ v)
      exact h.trans_eq z.property.2.2.2.1)⟩)
 exact Finite.of_injective encode (by
   intro z w h
   apply Subtype.ext
   apply Prod.ext
   · exact congrArg (fun x=>x.1.val) h
   · funext v
     exact congrArg (fun x=>(x.2 v).val) h)

variable (hr:WP.Stable h0 (a+k))

/-- Literal root/block coordinates, preserving every original block.
The root-stable condition is the normal carrier type, not a result field. -/
def exteriorAllocationEquiv : VertexAllocation p g n h0 a≃ExteriorAllocation p g n h0 a where
 toFun z:=by
   have hg:=z.property.1
   have hc:=z.property.2.1
   have hEuler:=z.property.2.2.1
   have hCusps:=z.property.2.2.2.1
   have hst:=z.property.2.2.2.2
   refine ⟨((fun b=>z.val.1 (outer p b)),(fun b=>z.val.2 (outer p b))),?_,?_,?_⟩
   · exact (exterior_cusp_constraint p z.val.2 n a hc).mp hCusps
   · exact (exterior_genus_constraint p z.val.1 g h0 hg).mp hEuler
   · intro b
     change (1:ℤ)≤2*(z.val.1 (outer p b):ℤ)+z.val.2 (outer p b)+b.val.card-2
     have h:=((exterior_stable_constraint p z.val.1 z.val.2 h0 a hg hc).mp hst).2 b
     unfold WP.Stable at h
     omega
 invFun z:=by
   let gen:Fin (Fintype.card (Vertex p))→ℕ:=(rootBlockEquiv p).symm (h0,z.val.1)
   let cusps:Fin (Fintype.card (Vertex p))→ℕ:=(rootBlockEquiv p).symm (a,z.val.2)
   have hg:gen (root p)=h0:=congrArg Prod.fst ((rootBlockEquiv p).apply_symm_apply (h0,z.val.1))
   have hc:cusps (root p)=a:=congrArg Prod.fst ((rootBlockEquiv p).apply_symm_apply (a,z.val.2))
   have hgo:(fun b=>gen (outer p b))=z.val.1:=congrArg Prod.snd
     ((rootBlockEquiv p).apply_symm_apply (h0,z.val.1))
   have hco:(fun b=>cusps (outer p b))=z.val.2:=congrArg Prod.snd
     ((rootBlockEquiv p).apply_symm_apply (a,z.val.2))
   refine ⟨(gen,cusps),hg,hc,?_,?_,?_⟩
   · apply (exterior_genus_constraint p gen g h0 hg).mpr
     simpa only [←hgo] using z.property.2.1
   · apply (exterior_cusp_constraint p cusps n a hc).mpr
     simpa only [←hco] using z.property.1
   · apply (exterior_stable_constraint p gen cusps h0 a hg hc).mpr
     refine ⟨hr,?_⟩
     intro b
     have h:=z.property.2.2 b
     have hg':gen (outer p b)=z.val.1 b:=congrFun hgo b
     have hc':cusps (outer p b)=z.val.2 b:=congrFun hco b
     unfold WP.Stable
     omega
 left_inv z:=by
   apply Subtype.ext
   apply Prod.ext
   · apply (rootBlockEquiv p).injective
     rw [(rootBlockEquiv p).apply_symm_apply]
     exact Prod.ext z.property.1.symm rfl
   · apply (rootBlockEquiv p).injective
     rw [(rootBlockEquiv p).apply_symm_apply]
     exact Prod.ext z.property.2.1.symm rfl
 right_inv z:=by
   apply Subtype.ext
   apply Prod.ext
   · change (fun b=>((rootBlockEquiv p).symm (h0,z.val.1)) (outer p b))=z.val.1
     exact congrArg (fun z:ℕ×(Block p→ℕ)=>z.2) ((rootBlockEquiv p).apply_symm_apply (h0,z.val.1))
   · change (fun b=>((rootBlockEquiv p).symm (a,z.val.2)) (outer p b))=z.val.2
     exact congrArg (fun z:ℕ×(Block p→ℕ)=>z.2) ((rootBlockEquiv p).apply_symm_apply (a,z.val.2))

include hr in
/-- Exterior sums are genuinely finite consequences of original Euler
and label conservation, with ALL natural assignments still in the type. -/
theorem finiteExteriorAllocation : Finite (ExteriorAllocation p g n h0 a) :=
 Finite.of_equiv (VertexAllocation p g n h0 a) (exteriorAllocationEquiv p g n h0 a hr)

end WP.V5.ExteriorSource
