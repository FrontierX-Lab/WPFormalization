import Papers.WP.Proof.Local.SlotMatching.EdgePattern
import Papers.WP.Proof.Local.CutLabellingCovariance.Sides

/-! The inverse matching has the EXACT original pairs/blocks, not merely
the same number of slots. Root matching and physical edge order are literal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SlotMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex WP.Critical WP.V5.CutLabCovariance
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)
  (M:NominalMatching D c p)

/-- Exact labelled physical EDGE assignment before any length substitution. -/
theorem labOfMatching_edge (i:Fin k) :
    M.2.2.1 (edgeOf D c (labOfMatching D c p M) i)=
      edgeOf ((skeleton p).cutData M.1 M.2.1) (root p) (labData p M.1 M.2.1) i :=
  congrArg Prod.fst (labOfMatching_complete D c p M i)

/-- Actual opposite vertices, including loop root-to-root sides. -/
theorem labOfMatching_opposite (i:Fin k) :
    M.2.2.2.val.vertexEquiv (oppositeVertex D c (labOfMatching D c p M) i)=
      oppositeVertex ((skeleton p).cutData M.1 M.2.1) (root p) (labData p M.1 M.2.1) i := by
  have h:=labOfMatching_complete D c p M i
  rcases M with ⟨gen,cusps,e,I,hroot⟩
  let L:=labOfMatching D c p ⟨gen,cusps,e,I,hroot⟩
  change (e (L i).val.1,if I.flip (L i).val.1 then (L i).val.2.rev else (L i).val.2)=
    (labData p gen cusps i).val at h
  change I.vertexEquiv (D.edgeVertex ((L i).val.1,(L i).val.2.rev))=
    ((skeleton p).cutData gen cusps).edgeVertex
      ((labData p gen cusps i).val.1,(labData p gen cusps i).val.2.rev)
  rw [I.edge_eq]
  change ((skeleton p).cutData gen cusps).edgeVertex
      (e (L i).val.1,if I.flip (L i).val.1 then (L i).val.2.rev.rev else (L i).val.2.rev)=_
  rw [←h]
  cases hb:I.flip (L i).val.1 <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]

theorem labOfMatching_self (f:Fin r) :
    f∈selfEdges D c ↔M.2.2.1 f∈selfEdges ((skeleton p).cutData M.1 M.2.1) (root p) := by
  rcases M with ⟨gen,cusps,e,I,hroot⟩
  have h:=selfEdges_transport I c
  rw [hroot] at h
  change f∈selfEdges D c ↔e f∈selfEdges ((skeleton p).cutData gen cusps) (root p)
  rw [←h]
  exact edgeLabelling_self ((skeleton p).cutData gen cusps) e (root p) f

theorem labOfMatching_pair (f:Fin r) :
    pairFiber D c (labOfMatching D c p M) f=
      pairFiber ((skeleton p).cutData M.1 M.2.1) (root p) (labData p M.1 M.2.1) (M.2.2.1 f) := by
  ext i
  rw [mem_pairFiber,mem_pairFiber,←labOfMatching_edge D c p M i]
  exact M.2.2.1.injective.eq_iff.symm

theorem labOfMatching_pairs : pairs D c (labOfMatching D c p M)=p.pairs := by
  calc
    _=pairs ((skeleton p).cutData M.1 M.2.1) (root p) (labData p M.1 M.2.1):=by
      ext a
      constructor
      · intro ha
        obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ha
        exact Finset.mem_image.mpr ⟨M.2.2.1 f,(labOfMatching_self D c p M f).mp hf,
          (labOfMatching_pair D c p M f).symm⟩
      · intro ha
        obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ha
        refine Finset.mem_image.mpr ⟨M.2.2.1.symm f,?_,?_⟩
        · apply (labOfMatching_self D c p M _).mpr
          simpa only [Equiv.apply_symm_apply] using hf
        · rw [labOfMatching_pair,Equiv.apply_symm_apply]
    _=p.pairs:=pairs_original p M.1 M.2.1

theorem labOfMatching_outer (v:Fin D.components) :
    outerFiber ((skeleton p).cutData M.1 M.2.1) (root p) (labData p M.1 M.2.1)
      (M.2.2.2.val.vertexEquiv v)=outerFiber D c (labOfMatching D c p M) v := by
  ext i
  rw [mem_outerFiber,mem_outerFiber,←labOfMatching_opposite D c p M i]
  exact M.2.2.2.val.vertexEquiv.injective.eq_iff

theorem labOfMatching_outside :
    outsideVertices ((skeleton p).cutData M.1 M.2.1) (root p) (labData p M.1 M.2.1)=
      (outsideVertices D c (labOfMatching D c p M)).map M.2.2.2.val.vertexEquiv.toEmbedding := by
  ext v
  obtain ⟨w,rfl⟩:=M.2.2.2.val.vertexEquiv.surjective v
  have hn:(M.2.2.2.val.vertexEquiv w≠root p)↔w≠c:=by
    constructor
    · intro h hw
      exact h ((congrArg M.2.2.2.val.vertexEquiv hw).trans M.2.2.2.property)
    · intro h he
      exact h (M.2.2.2.val.vertexEquiv.injective (he.trans M.2.2.2.property.symm))
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_outsideVertices]
  exact and_congr hn (Iff.of_eq (congrArg (fun s:Finset (Fin k)=>s.Nonempty)
    (labOfMatching_outer D c p M w)))

theorem labOfMatching_blocks : blocks D c (labOfMatching D c p M)=p.blocks := by
  have h:blocks ((skeleton p).cutData M.1 M.2.1) (root p) (labData p M.1 M.2.1)=
      blocks D c (labOfMatching D c p M):=by
    unfold blocks
    rw [labOfMatching_outside]
    ext a
    simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,he⟩
      refine ⟨w,hw,?_⟩
      rw [←labOfMatching_outer D c p M w]
      exact he
    · rintro ⟨v,hv,he⟩
      refine ⟨M.2.2.2.val.vertexEquiv v,⟨v,hv,rfl⟩,?_⟩
      rw [labOfMatching_outer]
      exact he
  exact h.symm.trans (blocks_original p M.1 M.2.1)

theorem labOfMatching_exterior :
    ∃i:Fin k,oppositeVertex D c (labOfMatching D c p M) i≠c := by
  obtain ⟨i,hi⟩:=source_exterior p M.1 M.2.1
  refine ⟨i,fun he=>hi ?_⟩
  exact (labOfMatching_opposite D c p M i).symm.trans
    ((congrArg M.2.2.2.val.vertexEquiv he).trans M.2.2.2.property)

/-- The inverse recovers the WHOLE original pattern exactly, not merely
its degree. No large-genus, class-count, or statistical premise is needed. -/
theorem labOfMatching_pattern :
    toSlotPattern D c (labOfMatching D c p M) (labOfMatching_exterior D c p M)=p := by
  apply slotPattern_ext
  · exact labOfMatching_pairs D c p M
  · exact labOfMatching_blocks D c p M

end WP.V5.SlotMatching
