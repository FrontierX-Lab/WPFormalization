import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Routing
import Papers.WP.Proof.RandomGeometry.V5BCNative.BlobComponent.InteriorComponent
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The physical REAL patch interior is connected through its actual paired
sides. The proof reuses the already proved full original blob/no-escape facts. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

def InteriorPair (p : PatchShape) (i j : InteriorIndex p) : Prop :=
  ∃ a b : Fin 3, indexedPaired p.shape (interiorEmbedding p i) a (interiorEmbedding p j) b

lemma interior_pair_connected (p : PatchShape) (x : Coordinates p.shape) (hx : PatchCutRules p x)
    (i j : InteriorIndex p) : Relation.EqvGen (InteriorPair p) i j := by
  let F : FiniteTree := ⟨p.shape,x⟩
  have hlift : ∀ u v : Vertex (.inl F), Relation.EqvGen (NoncutNeighbours (.inl F)) u v →
      ∀ a b : InteriorIndex p, interiorGeometricVertex p x a=u → interiorGeometricVertex p x b=v →
        Relation.EqvGen (InteriorPair p) a b := by
    intro u v huv
    induction huv with
    | rel u v h =>
      intro a b ha hb
      obtain ⟨s,t,hpair,_⟩ := h
      apply Relation.EqvGen.rel
      refine ⟨s,t,?_⟩
      apply (actual_Paired_indexed F _ _ _ _).mp
      exact ha.symm ▸ hb.symm ▸ hpair
    | refl u =>
      intro a b ha hb
      have he := (interiorGeometricVertex p x).injective (ha.trans hb.symm)
      subst b
      exact .refl _
    | symm u v _ ih =>
      intro a b ha hb
      exact .symm _ _ (ih b a hb ha)
    | trans u v w huv _ ihuv ihvw =>
      intro a b ha hb
      have hu : IsInterior p ((vertexIndexEquiv F).symm u) := by
        rw [←ha]
        change IsInterior p ((vertexIndexEquiv F).symm (vertexIndexEquiv F (interiorEmbedding p a)))
        rw [Equiv.symm_apply_apply]
        exact ⟨a,rfl⟩
      have hv := (patch_eqvGen_preserves_interior p x hx u v huv).mp hu
      obtain ⟨k,hk⟩ := hv
      have hk' : interiorGeometricVertex p x k=v := by
        change vertexIndexEquiv F (interiorEmbedding p k)=v
        rw [hk,Equiv.apply_symm_apply]
      exact .trans _ _ _ (ihuv a k ha hk') (ihvw k b hk' hb)
  have hb := patch_all_interior_same_blob p x hx (interiorEmbedding p j) ⟨j,rfl⟩
    (interiorEmbedding p i) ⟨i,rfl⟩
  exact hlift _ _ ((blobProjection_eq_iff _ _ _).mp hb) i j rfl rfl

/-- The usual simple graph of the actual paired interior sides. Dropping
self loops in the graph definition has no effect on reachability. -/
def interiorGraph (p : PatchShape) : SimpleGraph (InteriorIndex p) where
  Adj i j := i≠j ∧ InteriorPair p i j
  symm := ⟨by
    intro i j h
    obtain ⟨a,b,hpair⟩ := h.2
    exact ⟨h.1.symm,b,a,hpair.elim Or.inr Or.inl⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

lemma actual_interior_reachable (p : PatchShape) (x : Coordinates p.shape) (hx : PatchCutRules p x)
    (i j : InteriorIndex p) : (interiorGraph p).Reachable i j := by
  have h := interior_pair_connected p x hx i j
  induction h with
  | rel i j hij =>
    by_cases he : i=j
    · subst j; exact SimpleGraph.Reachable.refl i
    · exact SimpleGraph.Adj.reachable ⟨he,hij⟩
  | refl i => exact SimpleGraph.Reachable.refl i
  | symm i j _ ih => exact ih.symm
  | trans i j k _ _ hij hjk => exact hij.trans hjk

end WP.V5.Brownian.BC.DecorationPath
