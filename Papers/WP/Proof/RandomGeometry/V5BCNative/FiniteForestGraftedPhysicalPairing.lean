import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.LeafMate

/-! The exact original cut stubs are replaced by the first actual
child vertices and all actual parent/child triangle sides are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal ComponentPorts
open WP.V5.Brownian.BC.Geometry

def forestPatchTag (d : FiniteForestSeed) (v : VertexIndex d.1.shape) : ForestGraftTag d :=
  match (vertexPartitionEquiv d.1.shape).symm v with
  | .inl c => .inl c
  | .inr i => .inr ⟨i,nodeRootIndex (forestSlotTree d i).1⟩

def forestLiftPatchVertex (d : FiniteForestSeed) (v : VertexIndex d.1.shape) :
    GraftVertex (finiteGraftedData d) :=
  forestGraftTagVertex d (forestPatchTag d v)

theorem forestPatchTag_cubic (d : FiniteForestSeed) (i : CubicIndex d.1.shape) :
    forestPatchTag d (embedCubic d.1.shape i) = .inl i := by
  have h : (vertexPartitionEquiv d.1.shape).symm (embedCubic d.1.shape i) = .inl i := by
    change (vertexPartitionEquiv d.1.shape).symm (.inr (embedCubicNode d.1.shape i)) = _
    rw [← vertexPartition_cubic,(vertexPartitionEquiv d.1.shape).symm_apply_apply]
  rw [forestPatchTag,h]

theorem forestPatchTag_leaf (d : FiniteForestSeed) (i : LeafIndex d.1.shape) :
    forestPatchTag d (embedLeaf d.1.shape i) = .inr ⟨i,nodeRootIndex (forestSlotTree d i).1⟩ := by
  unfold forestPatchTag
  rw [← vertexPartition_leaf,(vertexPartitionEquiv d.1.shape).symm_apply_apply]

private theorem cast_nodeRoot {a b : FiniteTree} (h : a = b) :
    cast (congrArg (fun t : FiniteTree => NodeIndex t.1) h) (nodeRootIndex a.1) =
      nodeRootIndex b.1 := by cases h; rfl

theorem forestLiftPatchVertex_interior (d : FiniteForestSeed) (i : InteriorIndex d.1) :
    forestLiftPatchVertex d (interiorEmbedding d.1 i) = .inl i := by
  cases i with
  | inl c =>
    change forestGraftTagVertex d (forestPatchTag d (vertexPartitionEquiv d.1.shape (.inl c))) = _
    rw [vertexPartition_cubic]
    change forestGraftTagVertex d (forestPatchTag d (embedCubic d.1.shape c)) = _
    rw [forestPatchTag_cubic]
    rfl
  | inr r =>
    change forestGraftTagVertex d (forestPatchTag d (vertexPartitionEquiv d.1.shape
      (.inr (redPieceLeaf d.1 r)))) = _
    rw [vertexPartition_leaf,forestPatchTag_leaf,
      forestGraftTagVertex_red d _ (actualRedPiece_slot d.1 r)]
    congr 2
    exact Subsingleton.elim _ _

theorem forestLiftPatchVertex_black (d : FiniteForestSeed) (p : BlackPort d.1) :
    forestLiftPatchVertex d (embedLeaf d.1.shape p.val) =
      .inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩ := by
  rw [forestLiftPatchVertex,forestPatchTag_leaf,forestGraftTagVertex_black d p.val p.property]
  have hCast := cast_nodeRoot (forestSlotTree_black d p.val p.property)
  rw [hCast]
  have h := realNodeVertexEquiv_root d ⟨p.val,p.property⟩
  rw [h]
  cases p
  rfl

private theorem patch_vertex_cases (p : PatchShape) (v : VertexIndex p.shape) :
    (∃ i : InteriorIndex p, v = interiorEmbedding p i) ∨
    (∃ i : BlackPort p, v = embedLeaf p.shape i.val) := by
  obtain ⟨w,rfl⟩ := (vertexPartitionEquiv p.shape).surjective v
  rcases w with c | l
  · exact Or.inl ⟨.inl c,rfl⟩
  · by_cases hl : p.redLeaf = some l
    · let r := exactRedPiece p l hl
      refine Or.inl ⟨.inr r,?_⟩
      change vertexPartitionEquiv p.shape (.inr l) =
        vertexPartitionEquiv p.shape (.inr (redPieceLeaf p r))
      rw [exactRedPiece_slot]
    · exact Or.inr ⟨⟨l,hl⟩,vertexPartition_leaf p.shape l⟩

private theorem indexedPaired_leaf_side_zero (s : Shape) (i : LeafIndex s)
    (v : VertexIndex s) (j k : Fin 3) (h : indexedPaired s (embedLeaf s i) j v k) : j = 0 := by
  cases i with
  | inl u =>
    cases v with
    | inl a => exact (indexedPaired_incoming_incoming _ _ _ _ _ h).elim
    | inr a => exact ((indexedPaired_incoming _ _ _ _ _).mp h).1
  | inr i =>
    rcases h with h | h
    · cases v with
      | inl u => exact (indexedDirected_to_incoming _ _ _ _ _ h).elim
      | inr v =>
        exact (nodeDirected_from_leaf _ _ _ _ _ ((indexedDirected_nodes _ _ _ _ _).mp h)).elim
    · exact h.1

private theorem no_paired_black_stubs (d : FiniteForestSeed) (hc : BlobPatchCell d.1 d.2.1.1)
    (p q : BlackPort d.1) (j k : Fin 3) :
    ¬ indexedPaired d.1.shape (embedLeaf d.1.shape p.val) j (embedLeaf d.1.shape q.val) k := by
  intro h
  by_cases hs : d.1.shape = .nil
  · have hRed : d.1.redLeaf.isSome := by
      have hPos := hc.2.1
      rw [associatedCount_eq,hs] at hPos
      by_contra he
      simp [redBit,he,BinaryTree.numNodes] at hPos
    have hv : p.val = q.val := by
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp hRed
      have hp := p.property
      have hq := q.property
      have hl : ∀ a b c : LeafIndex d.1.shape, a ≠ c → b ≠ c → a = b := by
        rw [hs]
        rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;> tauto
      exact hl _ _ r (fun e => hp (hr.trans (congrArg some e.symm)))
        (fun e => hq (hr.trans (congrArg some e.symm)))
    rw [hv] at h
    have hn : ∀ (i : LeafIndex d.1.shape) (j k : Fin 3),
        ¬indexedPaired d.1.shape (embedLeaf d.1.shape i) j (embedLeaf d.1.shape i) k := by
      rw [hs]
      rintro (⟨⟩ | ⟨⟩) j k
      · exact indexedPaired_incoming_incoming .nil () () j k
      · change ¬indexedPaired .nil (.inr ()) j (.inr ()) k
        rw [indexedPaired_nodes]
        rintro (h | h) <;> exact nodeDirected_nil _ _ _ _ h
    exact hn _ _ _ h
  · obtain ⟨c,l,hl⟩ := actual_leaf_cubic_neighbor d.1.shape hs p.val
    rw [vertexPartition_leaf] at hl
    have h0 := indexedPaired_leaf_side_zero _ _ _ _ _ h
    subst j
    obtain ⟨hv,_⟩ := indexedPaired_unique _ _ _ _ _ _ _ h hl.symm
    rw [← vertexPartition_leaf] at hv
    cases (vertexPartitionEquiv d.1.shape).injective hv

def explicitForestPaired (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d))
    (j : Fin 3) (w : GraftVertex (finiteGraftedData d)) (k : Fin 3) : Prop :=
  (∃ a b : VertexIndex d.1.shape, v = forestLiftPatchVertex d a ∧ w = forestLiftPatchVertex d b ∧
    indexedPaired d.1.shape a j b k) ∨
  (∃ (i : LeafIndex d.1.shape) (a b : NodeIndex (forestSlotTree d i).1),
    v = forestGraftTagVertex d (.inr ⟨i,a⟩) ∧ w = forestGraftTagVertex d (.inr ⟨i,b⟩) ∧
    nodePaired (forestSlotTree d i).1 a j b k)

private theorem paired_real_indices (t : FiniteTree) (v w : NodeIndex t.1) (j k : Fin 3) :
    Paired (.inl t) (realNodeVertexEquiv t v).val j (realNodeVertexEquiv t w).val k ↔
      nodePaired t.1 v j w k := by
  rw [realNodeVertexEquiv_val,realNodeVertexEquiv_val,actual_Paired_indexed,indexedPaired_nodes]

private theorem cast_nodePaired {s t : FiniteTree} (h : s = t) (v w : NodeIndex s.1) (j k : Fin 3) :
    let f := congrArg (fun t : FiniteTree => NodeIndex t.1) h
    nodePaired t.1 (cast f v) j (cast f w) k ↔ nodePaired s.1 v j w k := by
  cases h
  rfl

theorem explicitForestPaired_iff (d : FiniteForestSeed) (hc : BlobPatchCell d.1 d.2.1.1)
    (v : GraftVertex (finiteGraftedData d)) (j : Fin 3)
    (w : GraftVertex (finiteGraftedData d)) (k : Fin 3) :
    explicitForestPaired d v j w k ↔ forestPaired d v j w k := by
  constructor
  · rintro (⟨a,b,rfl,rfl,hp⟩ | ⟨i,a,b,rfl,rfl,hp⟩)
    · rcases patch_vertex_cases d.1 a with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
        rcases patch_vertex_cases d.1 b with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · rw [forestLiftPatchVertex_interior,forestLiftPatchVertex_interior]
        exact Or.inl ⟨a,b,rfl,rfl,(actual_Paired_indexed _ _ _ _ _).mpr hp⟩
      · rw [forestLiftPatchVertex_interior,forestLiftPatchVertex_black]
        have hk := indexedPaired_leaf_side_zero _ _ _ _ _ hp.symm
        subst k
        rw [← vertexPartition_leaf] at hp
        exact Or.inr (Or.inr (Or.inl ⟨b,a,rfl,rfl,rfl,(actual_Paired_indexed _ _ _ _ _).mpr hp⟩))
      · rw [forestLiftPatchVertex_black,forestLiftPatchVertex_interior]
        have hj := indexedPaired_leaf_side_zero _ _ _ _ _ hp
        subst j
        have hRev := hp.symm
        rw [← vertexPartition_leaf] at hRev
        exact Or.inr (Or.inr (Or.inr ⟨a,b,rfl,rfl,rfl,(actual_Paired_indexed _ _ _ _ _).mpr hRev⟩))
      · exact (no_paired_black_stubs d hc a b j k hp).elim
    · by_cases hi : d.1.redLeaf = some i
      · have hNil := cast_nodePaired (forestSlotTree_red d i hi) a b j k
        have h := hNil.mpr hp
        rcases h with h | h <;> exact (nodeDirected_nil _ _ _ _ h).elim
      · rw [forestGraftTagVertex_black d i hi,forestGraftTagVertex_black d i hi]
        exact Or.inr (Or.inl ⟨⟨i,hi⟩,_,_,rfl,rfl,(paired_real_indices _ _ _ _ _).mpr
          ((cast_nodePaired (forestSlotTree_black d i hi) a b j k).mpr hp)⟩)
  · rintro (⟨a,b,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ | ⟨p,a,rfl,rfl,rfl,hp⟩ | ⟨p,b,rfl,rfl,rfl,hp⟩)
    · exact Or.inl ⟨interiorEmbedding d.1 a,interiorEmbedding d.1 b,
        (forestLiftPatchVertex_interior _ _).symm,(forestLiftPatchVertex_interior _ _).symm,
        (actual_Paired_indexed _ _ _ _ _).mp hp⟩
    · let f := congrArg (fun t : FiniteTree => NodeIndex t.1) (forestSlotTree_black d p.val p.property)
      obtain ⟨a,rfl⟩ := (realNodeVertexEquiv (d.2.2 p)).surjective a
      obtain ⟨b,rfl⟩ := (realNodeVertexEquiv (d.2.2 p)).surjective b
      refine Or.inr ⟨p.val,cast f.symm a,cast f.symm b,?_,?_,?_⟩
      · rw [forestGraftTagVertex_black d p.val p.property]
        change _ = (Sum.inr ⟨p,realNodeVertexEquiv _ (cast f (cast f.symm a))⟩ :
          GraftVertex (finiteGraftedData d))
        rw [cast_cast,cast_eq]
      · rw [forestGraftTagVertex_black d p.val p.property]
        change _ = (Sum.inr ⟨p,realNodeVertexEquiv _ (cast f (cast f.symm b))⟩ :
          GraftVertex (finiteGraftedData d))
        rw [cast_cast,cast_eq]
      · have h := (paired_real_indices _ _ _ _ _).mp hp
        exact (cast_nodePaired (forestSlotTree_black d p.val p.property).symm a b j k).mpr h
    · refine Or.inl ⟨interiorEmbedding d.1 a,embedLeaf d.1.shape p.val,
        (forestLiftPatchVertex_interior _ _).symm,(forestLiftPatchVertex_black _ _).symm,?_⟩
      rw [← vertexPartition_leaf]
      exact (actual_Paired_indexed _ _ _ _ _).mp hp
    · refine Or.inl ⟨embedLeaf d.1.shape p.val,interiorEmbedding d.1 b,
        (forestLiftPatchVertex_black _ _).symm,(forestLiftPatchVertex_interior _ _).symm,?_⟩
      rw [← vertexPartition_leaf]
      exact ((actual_Paired_indexed _ _ _ _ _).mp hp).symm

end WP.V5.Brownian.BC.FiniteForestCoding
