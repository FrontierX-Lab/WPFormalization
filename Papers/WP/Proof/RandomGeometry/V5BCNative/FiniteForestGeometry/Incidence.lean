import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.Rotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.Frontier
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.LeafMate

/-! In the actual complete finite forest, a leaf's sole incident side is
side zero. This will force every leaf chart rotation to be the identity. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestGeometry
open Common VertexRoot FiniteAnySidePriorProposal ComponentOriginal ComponentPorts
open WP.V5.Brownian.BC.Geometry CyclicReroot

lemma finite_leaf_index (t : FiniteTree) (v : Vertex (.inl t)) (hv : IsLeaf (.inl t) v) :
    ∃ i : LeafIndex t.1, vertexIndexEquiv t (embedLeaf t.1 i)=v := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨i,rfl⟩ := (vertexPartitionEquiv t.1).surjective i
  cases i with
  | inl c =>
    change vertexAngles (.inl t) (actualCubicVertex t c)=none at hv
    unfold actualCubicVertex at hv
    rw [actual_vertexAngles_cubic] at hv
    contradiction
  | inr i => exact ⟨i,by rw [vertexPartition_leaf]⟩

lemma finite_leaf_paired_zero (t : FiniteTree) (v w : Vertex (.inl t)) (j k : Fin 3)
    (hv : IsLeaf (.inl t) v) (hp : Paired (.inl t) v j w k) : j=0 := by
  obtain ⟨i,rfl⟩ := finite_leaf_index t v hv
  obtain ⟨u,rfl⟩ := (vertexIndexEquiv t).surjective w
  exact indexedPaired_leaf_zero t.1 i u j k ((actual_Paired_indexed t _ _ _ _).mp hp)

lemma finite_leaf_has_pair (t : FiniteTree) (v : Vertex (.inl t)) (hv : IsLeaf (.inl t) v) :
    ∃ (w : Vertex (.inl t)) (k : Fin 3), Paired (.inl t) v 0 w k := by
  obtain ⟨i,rfl⟩ := finite_leaf_index t v hv
  refine ⟨vertexIndexEquiv t (leafMate t.1 i).1,(leafMate t.1 i).2,?_⟩
  simpa only [actualLeafVertex,vertexPartition_leaf,Paired] using (actual_leafMate_paired t i).symm

lemma forest_leaf_paired_zero (d : FiniteForestSeed)
    (v w : GraftVertex (finiteGraftedData d)) (j k : Fin 3)
    (hv : forestLeaf d v) (hp : forestPaired d v j w k) : j=0 := by
  rcases hp with ⟨i,l,rfl,rfl,hp⟩ | ⟨p,a,b,rfl,rfl,hp⟩ |
    ⟨p,i,rfl,rfl,hk,hp⟩ | ⟨p,i,rfl,rfl,hj,hp⟩
  · exact finite_leaf_paired_zero _ _ _ j k hv hp
  · exact finite_leaf_paired_zero _ _ _ j k hv hp
  · exact finite_leaf_paired_zero _ _ _ j 0 hv hp
  · exact hj

end WP.V5.Brownian.BC.FiniteForestGeometry
