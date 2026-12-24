import Papers.WP.Proof.Local.SourceSlotRealization.Partition
import Papers.WP.Proof.Critical.CutSkeletonDegree

/-! The actual source graph: a root, one vertex per exterior block,
one loop per paired pair, and one root-to-block edge per external slot. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SourceSlotRealization
open Set WP.External WP.Critical WP.V5.Local
variable {k : ℕ} (p : SlotPattern k)

abbrev Vertex := Unit⊕Block p
instance : Fintype (Vertex p) := inferInstanceAs (Fintype (_⊕_))

def vertexLab : Vertex p≃Fin (Fintype.card (Vertex p)) := Fintype.equivFin _
def edgeLab : p.Edge≃Fin (Fintype.card p.Edge) := Fintype.equivFin _
def root : Fin (Fintype.card (Vertex p)) := vertexLab p (Sum.inl ())
def outer (b : Block p) : Fin (Fintype.card (Vertex p)) := vertexLab p (Sum.inr b)

def rawVertex : p.Edge×Fin 2→Vertex p
  | (Sum.inl _,_)=>Sum.inl ()
  | (Sum.inr i,b)=>if b=0 then Sum.inl () else Sum.inr (blockOf p i)

def skeleton : CutSkeleton (Fintype.card p.Edge) (Fintype.card (Vertex p)) where
  edgeVertex q:=vertexLab p (rawVertex p ((edgeLab p).symm q.1,q.2))

lemma rawVertex_zero (e : p.Edge) : rawVertex p (e,0)=Sum.inl () := by
  cases e <;> simp only [rawVertex,ite_true]

lemma rawVertex_external_one (i : {i // i∈p.externalSlots}) :
    rawVertex p (Sum.inr i,1)=Sum.inr (blockOf p i) := by norm_num [rawVertex]

/-- All source edges meet the carrier, PROVED from original pattern data. -/
theorem skeleton_star (e : Fin (Fintype.card p.Edge)) :
    ∃ b : Fin 2,(skeleton p).edgeVertex (e,b)=root p := by
  refine ⟨0,?_⟩
  exact congrArg (vertexLab p) (rawVertex_zero p ((edgeLab p).symm e))

lemma outer_ne_root (b : Block p) : outer p b≠root p := by
  intro he
  have hh := (vertexLab p).injective he
  cases hh

lemma skeleton_external (i : {i // i∈p.externalSlots}) :
    (skeleton p).edgeVertex (edgeLab p (Sum.inr i),0)=root p ∧
    (skeleton p).edgeVertex (edgeLab p (Sum.inr i),1)=outer p (blockOf p i) := by
  constructor
  · simp only [skeleton,Equiv.symm_apply_apply,rawVertex_zero,root]
  · simp only [skeleton,Equiv.symm_apply_apply,rawVertex_external_one,outer]

lemma root_outer_adjacent (b : Block p) :
    (skeleton p).emptyCuspData.AdjacentWithin Finset.univ (root p) (outer p b) := by
  obtain ⟨i,hi⟩ := p.block_nonempty b.val b.property
  let a : {i // i∈p.externalSlots}:=⟨i,block_mem_external p b hi⟩
  have he:=skeleton_external p a
  have hb : blockOf p a=b := blockOf_eq_of_mem p a b hi
  refine ⟨Finset.mem_univ _,Finset.mem_univ _,edgeLab p (Sum.inr a),Or.inl ⟨he.1,?_⟩⟩
  change (skeleton p).edgeVertex (edgeLab p (Sum.inr a),1)=outer p b
  rw [←hb]
  exact he.2

lemma path_from_root (v : Vertex p) : Relation.ReflTransGen
    ((skeleton p).emptyCuspData.AdjacentWithin Finset.univ) (root p) (vertexLab p v) := by
  rcases v with u|b
  · cases u
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (root_outer_adjacent p b)

lemma path_to_root (v : Vertex p) : Relation.ReflTransGen
    ((skeleton p).emptyCuspData.AdjacentWithin Finset.univ) (vertexLab p v) (root p) := by
  rcases v with u|b
  · cases u
    exact Relation.ReflTransGen.refl
  · obtain ⟨ha,hb,e,he|he⟩ := root_outer_adjacent p b
    · exact Relation.ReflTransGen.single ⟨hb,ha,e,Or.inr ⟨he.2,he.1⟩⟩
    · exact Relation.ReflTransGen.single ⟨hb,ha,e,Or.inl ⟨he.2,he.1⟩⟩

/-- Connectedness is also produced; it is not supplied as a source field. -/
theorem skeleton_connected : (skeleton p).Connected := by
  refine ⟨⟨root p,Finset.mem_univ _⟩,?_⟩
  intro a _ha b _hb
  simpa only [Equiv.apply_symm_apply] using
    (path_to_root p ((vertexLab p).symm a)).trans (path_from_root p ((vertexLab p).symm b))

lemma source_edge_count : Fintype.card p.Edge=k-p.selfPairs := SlotProof.edge_count_proof p
lemma source_vertex_count : Fintype.card (Vertex p)=1+p.exteriorCount := by
  simp only [Vertex,Fintype.card_sum,Fintype.card_unit,Fintype.card_coe,SlotPattern.exteriorCount]

end WP.V5.SourceSlotRealization
