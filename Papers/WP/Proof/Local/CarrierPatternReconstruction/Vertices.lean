import Papers.WP.Proof.Local.CarrierPatternReconstruction.Edges

/-! The SAME actual exterior vertices are recovered bijectively from the
partition blocks; connectedness rules out invisible vertices. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃i:Fin k,oppositeVertex D c lab i≠c)

/-- Existing complete actual block bijection, with the recovered source type. -/
def outsideBlockEquiv : {v:Fin D.components //v∈outsideVertices D c lab}≃
    Block (recovered D c lab hExterior) := CutSlot.outsideBlockEquiv D c lab

def blockVertex (b:Block (recovered D c lab hExterior)) : Fin D.components :=
  ((outsideBlockEquiv D c lab hExterior).symm b).val

theorem blockVertex_ne_root (b:Block (recovered D c lab hExterior)) :
    blockVertex D c lab hExterior b≠c :=
  ((mem_outsideVertices D c lab _).mp ((outsideBlockEquiv D c lab hExterior).symm b).property).1

theorem blockVertex_fibre (b:Block (recovered D c lab hExterior)) :
    outerFiber D c lab (blockVertex D c lab hExterior b)=b.val :=
  congrArg Subtype.val ((outsideBlockEquiv D c lab hExterior).apply_symm_apply b)

theorem blockVertex_injective : Function.Injective (blockVertex D c lab hExterior) := by
  intro b d he
  have hh: (outsideBlockEquiv D c lab hExterior).symm b=
      (outsideBlockEquiv D c lab hExterior).symm d:=Subtype.ext he
  exact (outsideBlockEquiv D c lab hExterior).symm.injective hh

theorem blockVertex_surjective_outer
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (v:Fin D.components) (hv:v≠c) : ∃b,blockVertex D c lab hExterior b=v := by
  have hmem:v∈outsideVertices D c lab:=by
    rw [outsideVertices_eq D c lab hConnected hStar]
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact hv
  exact ⟨outsideBlockEquiv D c lab hExterior ⟨v,hmem⟩,
    congrArg Subtype.val ((outsideBlockEquiv D c lab hExterior).symm_apply_apply _)⟩

def vertexMap : Vertex (recovered D c lab hExterior)→Fin D.components
  | Sum.inl _=>c
  | Sum.inr b=>blockVertex D c lab hExterior b

lemma vertexMap_injective : Function.Injective (vertexMap D c lab hExterior) := by
  rintro (a|b) (d|e) he
  · cases a;cases d;rfl
  · exact False.elim (blockVertex_ne_root D c lab hExterior e he.symm)
  · exact False.elim (blockVertex_ne_root D c lab hExterior b he)
  · exact congrArg Sum.inr (blockVertex_injective D c lab hExterior he)

lemma vertexMap_surjective
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    Function.Surjective (vertexMap D c lab hExterior) := by
  intro v
  by_cases hv:v=c
  · exact ⟨Sum.inl (),hv.symm⟩
  · obtain ⟨b,hb⟩:=blockVertex_surjective_outer D c lab hExterior hConnected hStar v hv
    exact ⟨Sum.inr b,hb⟩

/-- Complete actual vertex matching, not an equal-cardinality replacement. -/
def physicalVertexEquiv
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    Vertex (recovered D c lab hExterior)≃Fin D.components :=
  Equiv.ofBijective (vertexMap D c lab hExterior)
    ⟨vertexMap_injective D c lab hExterior,vertexMap_surjective D c lab hExterior hConnected hStar⟩

/-- The reconstructed root is the SAME original carrier vertex. -/
@[simp] theorem physicalVertexEquiv_root
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    physicalVertexEquiv D c lab hExterior hConnected hStar (Sum.inl ())=c := rfl

/-- The complete block retains the ACTUAL opposite vertex of each slot. -/
theorem blockVertex_of_external (i:{i:Fin k //i∈(recovered D c lab hExterior).externalSlots}) :
    blockVertex D c lab hExterior (blockOf (recovered D c lab hExterior) i)=oppositeVertex D c lab i.val := by
  have hi:=blockOf_mem (recovered D c lab hExterior) i
  rw [←blockVertex_fibre D c lab hExterior] at hi
  exact ((mem_outerFiber D c lab _ i.val).mp hi).symm

theorem physical_vertex_count
    (hConnected:D.ConnectedWithin Finset.univ)
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    D.components=1+(recovered D c lab hExterior).exteriorCount := by
  have he:=Fintype.card_congr (physicalVertexEquiv D c lab hExterior hConnected hStar)
  rw [Fintype.card_fin] at he
  exact he.symm.trans (source_vertex_count _)
end WP.V5.CarrierRecords
