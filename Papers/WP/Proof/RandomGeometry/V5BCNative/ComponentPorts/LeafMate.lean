import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.UniquePair
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The unique actual finite-tree neighbor of a polygon leaf port. The
forward definition chooses from a PROVED unique paired-side characterization,
not from a free side-pairing/geometric decoder parameter. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentPorts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts ComponentOriginal ComponentColors

theorem leafMate_exists (s : Shape) (i : LeafIndex s) :
    ∃ q : VertexIndex s×Fin 3, indexedPaired s q.1 q.2 (embedLeaf s i) 0 := by
  by_cases hs : s=.nil
  · subst s
    cases i with
    | inl i =>
      cases i
      refine ⟨(Sum.inr (),0),?_⟩
      exact ((indexedPaired_incoming .nil () () 0 0).mpr ⟨rfl,rfl,rfl⟩).symm
    | inr i =>
      cases i
      refine ⟨(Sum.inl (),0),?_⟩
      exact (indexedPaired_incoming .nil () () 0 0).mpr ⟨rfl,rfl,rfl⟩
  · obtain ⟨c,j,hp⟩ := actual_leaf_cubic_neighbor s hs i
    refine ⟨(vertexPartitionEquiv s (Sum.inl c),j),?_⟩
    simpa only [vertexPartition_leaf] using hp

def leafMate (s : Shape) (i : LeafIndex s) : VertexIndex s×Fin 3 := choose (leafMate_exists s i)

theorem leafMate_paired (s : Shape) (i : LeafIndex s) :
    indexedPaired s (leafMate s i).1 (leafMate s i).2 (embedLeaf s i) 0 := choose_spec (leafMate_exists s i)

theorem leafMate_unique (s : Shape) (i : LeafIndex s) (q : VertexIndex s×Fin 3)
    (hq : indexedPaired s q.1 q.2 (embedLeaf s i) 0) : leafMate s i=q := by
  obtain ⟨hv,hj⟩ := indexedPaired_unique s (embedLeaf s i) (leafMate s i).1 q.1
    0 (leafMate s i).2 q.2 (leafMate_paired s i).symm hq.symm
  exact Prod.ext hv hj

theorem leafMate_injective (s : Shape) : Function.Injective (leafMate s) := by
  intro i j h
  have hp := leafMate_paired s j
  rw [←h] at hp
  obtain ⟨he,h0⟩ := indexedPaired_unique s (leafMate s i).1 (embedLeaf s i) (embedLeaf s j)
    (leafMate s i).2 0 0 (leafMate_paired s i) hp
  have hh : vertexPartitionEquiv s (Sum.inr i)=vertexPartitionEquiv s (Sum.inr j) := by
    rw [vertexPartition_leaf,vertexPartition_leaf]
    exact he
  exact Sum.inr.inj ((vertexPartitionEquiv s).injective hh)

theorem actual_leafMate_paired (t : FiniteTree) (i : LeafIndex t.1) :
    Paired (.inl t) (vertexIndexEquiv t (leafMate t.1 i).1) (leafMate t.1 i).2 (actualLeafVertex t i) 0 := by
  apply (actual_Paired_indexed t _ _ (vertexPartitionEquiv t.1 (Sum.inr i)) 0).mpr
  simpa only [vertexPartition_leaf] using leafMate_paired t.1 i

theorem leafMate_nil_incoming : leafMate .nil (Sum.inl ())=(Sum.inr (),0) := by
  apply leafMate_unique
  exact ((indexedPaired_incoming .nil () () 0 0).mpr ⟨rfl,rfl,rfl⟩).symm

theorem leafMate_nil_terminal : leafMate .nil (Sum.inr ())=(Sum.inl (),0) := by
  apply leafMate_unique
  exact (indexedPaired_incoming .nil () () 0 0).mpr ⟨rfl,rfl,rfl⟩

theorem leafMate_cubic (s : Shape) (hs : s≠.nil) (i : LeafIndex s) :
    ∃ c : CubicIndex s, (leafMate s i).1=vertexPartitionEquiv s (Sum.inl c) := by
  obtain ⟨c,j,hp⟩ := actual_leaf_cubic_neighbor s hs i
  have he : leafMate s i=(vertexPartitionEquiv s (Sum.inl c),j) :=
    leafMate_unique s i _ (by simpa only [vertexPartition_leaf] using hp)
  exact ⟨c,congrArg Prod.fst he⟩

end WP.V5.Brownian.BC.ComponentPorts
