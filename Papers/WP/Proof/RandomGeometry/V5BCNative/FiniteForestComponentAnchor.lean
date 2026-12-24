import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualParentTree.Parents
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPorts.UniquePair

/-! Each original uncut component has one incoming address. Its highest
vertex is the implicit root leaf, or is attached across one actual parent
cut. Descendant addresses cannot cross that cut by an uncut path. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ActualParentTree ComponentPorts
open WP.V5.Brownian.BC.Geometry
open List

private def inBranch (s : Shape) (i : NodeIndex s) (v : VertexIndex s) : Prop :=
  ∃ a, vertexAddress s v = some a ∧ nodeAddress s i <+: a

private theorem indexedDirected_branch_forward (s : Shape) (i : NodeIndex s)
    (v w : VertexIndex s) (j k : Fin 3) (hd : indexedDirected s v j w k)
    (hv : inBranch s i v) : inBranch s i w := by
  obtain ⟨a,ha,hp⟩ := hv
  obtain ⟨_,b,hb,⟨_,hNone,_⟩ | ⟨a',d,hba,ha',_⟩⟩ := hd
  · rw [ha] at hNone
    cases hNone
  · have he := Option.some.inj (ha.symm.trans ha')
    exact ⟨b,hb,by rw [hba,← he]; exact List.prefix_append_of_prefix hp⟩

private theorem indexedDirected_branch_entry (s : Shape) (i : NodeIndex s)
    (v w : VertexIndex s) (j k : Fin 3) (hd : indexedDirected s v j w k)
    (hv : ¬ inBranch s i v) (hw : inBranch s i w) :
    w = .inr i ∧ k = 0 := by
  obtain ⟨a,ha,hp⟩ := hw
  obtain ⟨hk,b,hb,h⟩ := hd
  have he : a = b := Option.some.inj (ha.symm.trans hb)
  subst b
  have hEq : nodeAddress s i = a := by
    rcases h with ⟨hNil,_,_⟩ | ⟨b,d,hab,hb,_⟩
    · apply hp.eq_of_length_le
      simp [hNil]
    · have hLen : b.length < (nodeAddress s i).length := by
        by_contra! hLen
        exact hv ⟨b,hb,List.prefix_of_prefix_length_le hp
          (by rw [hab]; exact List.prefix_append b [d]) hLen⟩
      apply hp.eq_of_length_le
      simp [hab]
      omega
  cases w with
  | inl u => cases ha
  | inr w =>
    have hw' : nodeAddress s w = a := Option.some.inj ha
    exact ⟨congrArg Sum.inr (nodeAddress_injective s (hw'.trans hEq.symm)),hk⟩

/-- The actual parent seam of the given addressed vertex is a BC cut pair. -/
def parentCut (t : FiniteTree) (i : NodeIndex t.1) : Prop :=
  CutPair (.inl t)
    (vertexIndexEquiv t (parentIndex t.1 i)) (parentPort t.1 i)
    (vertexIndexEquiv t (.inr i)) 0

private theorem parentPaired (t : FiniteTree) (i : NodeIndex t.1) :
    Paired (.inl t)
      (vertexIndexEquiv t (parentIndex t.1 i)) (parentPort t.1 i)
      (vertexIndexEquiv t (.inr i)) 0 :=
  (actual_Paired_indexed t _ _ _ _).mpr (Or.inl (parent_indexedDirected t.1 i))

private theorem blocked_branch_noncut (t : FiniteTree) (i : NodeIndex t.1)
    (hCut : parentCut t i) {v w : Vertex (.inl t)}
    (hN : NoncutNeighbours (.inl t) v w) :
    inBranch t.1 i ((vertexIndexEquiv t).symm v) ↔
      inBranch t.1 i ((vertexIndexEquiv t).symm w) := by
  obtain ⟨v,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨w,rfl⟩ := (vertexIndexEquiv t).surjective w
  simp only [Equiv.symm_apply_apply]
  obtain ⟨j,k,hp,hn⟩ := hN
  have entry (a b : VertexIndex t.1) (j k : Fin 3)
      (hd : indexedDirected t.1 a j b k) (hOut : ¬ inBranch t.1 i a)
      (hIn : inBranch t.1 i b) : parentIndex t.1 i = a ∧ parentPort t.1 i = j ∧ b = .inr i ∧ k = 0 := by
    have ⟨hB,hK⟩ := indexedDirected_branch_entry t.1 i a b j k hd hOut hIn
    subst b k
    have ⟨hA,hJ⟩ := indexedPaired_unique t.1 (.inr i) (parentIndex t.1 i) a 0 (parentPort t.1 i) j
      (Or.inr (parent_indexedDirected t.1 i)) (Or.inr hd)
    exact ⟨hA,hJ,rfl,rfl⟩
  rcases (actual_Paired_indexed t v j w k).mp hp with hd | hd
  · refine ⟨indexedDirected_branch_forward t.1 i v w j k hd,?_⟩
    intro hw
    by_contra hv
    obtain ⟨rfl,rfl,rfl,rfl⟩ := entry v w j k hd hv hw
    exact hn hCut.2
  · refine ⟨?_,indexedDirected_branch_forward t.1 i w v k j hd⟩
    intro hv
    by_contra hw
    obtain ⟨rfl,rfl,rfl,rfl⟩ := entry w v k j hd hw hv
    exact hn ⟨hCut.2.2,hCut.2.1⟩

private theorem blocked_branch_component (t : FiniteTree) (i : NodeIndex t.1)
    (hCut : parentCut t i) {v w : Vertex (.inl t)}
    (h : blobProjection (.inl t) v = blobProjection (.inl t) w) :
    inBranch t.1 i ((vertexIndexEquiv t).symm v) ↔
      inBranch t.1 i ((vertexIndexEquiv t).symm w) := by
  have h' := (blobProjection_eq_iff _ _ _).mp h
  clear h
  induction h' with
  | refl => rfl
  | rel a b h => exact blocked_branch_noncut t i hCut h
  | symm a b h ih => exact ih.symm
  | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A path of actual indexed edges avoiding the parent of an addressed
vertex cannot enter its descendant branch from the original root. -/
theorem no_root_path_avoiding_parent (s : Shape) (i : NodeIndex s) :
    ¬ Relation.EqvGen (fun v w : VertexIndex s =>
      (∃ j k, indexedPaired s v j w k) ∧ v ≠ parentIndex s i ∧ w ≠ parentIndex s i)
      (.inl ()) (.inr i) := by
  have hEdge (v w : VertexIndex s) (j k : Fin 3)
      (h : indexedDirected s v j w k) (hn : v ≠ parentIndex s i) :
      inBranch s i v ↔ inBranch s i w := by
    refine ⟨indexedDirected_branch_forward s i v w j k h,?_⟩
    intro hw
    by_contra hv
    obtain ⟨rfl,rfl⟩ := indexedDirected_branch_entry s i v w j k h hv hw
    have hV := indexedPaired_unique s (.inr i) v (parentIndex s i) 0 j (parentPort s i)
      (Or.inr h) (Or.inr (parent_indexedDirected s i))
    exact hn hV.1
  have hPath (v w : VertexIndex s) (h : Relation.EqvGen
      (fun v w : VertexIndex s =>
        (∃ j k, indexedPaired s v j w k) ∧ v ≠ parentIndex s i ∧ w ≠ parentIndex s i) v w) :
      inBranch s i v ↔ inBranch s i w := by
    induction h with
    | refl => rfl
    | rel v w h =>
      obtain ⟨⟨j,k,h | h⟩,hv,hw⟩ := h
      · exact hEdge v w j k h hv
      · exact (hEdge w v k j h hw).symm
    | symm v w _ ih => exact ih.symm
    | trans v w u _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro h
  obtain ⟨_,hAddr,_⟩ := (hPath _ _ h).mpr ⟨_,rfl,List.prefix_rfl⟩
  cases hAddr

private def vertexDepth (s : Shape) (v : VertexIndex s) : ℕ :=
  Sum.elim (fun _ => 0) (fun i => (nodeAddress s i).length + 1) v

private theorem parentDepth_lt (s : Shape) (i : NodeIndex s) :
    vertexDepth s (parentIndex s i) < vertexDepth s (.inr i) := by
  cases hp : parentIndex s i with
  | inl u =>
    change 0 < (nodeAddress s i).length + 1
    omega
  | inr p =>
    have h := parent_indexedDirected s i
    rw [hp] at h
    obtain ⟨_,b,hb,_⟩ := (indexedDirected_nodes s p _ i 0).mp h
    change (nodeAddress s p).length + 1 < (nodeAddress s i).length + 1
    simp [hb]

/-- When the chosen component excludes the original incoming leaf, the
unique highest vertex is joined to its original parent by a cut. -/
theorem cutComponent_incoming_unique (t : FiniteTree) (v : Vertex (.inl t))
    (hRoot : blobProjection (.inl t) (vertexIndexEquiv t (.inl ())) ≠ blobProjection (.inl t) v) :
    ∃! i : NodeIndex t.1, parentCut t i ∧
      blobProjection (.inl t) (vertexIndexEquiv t (.inr i)) = blobProjection (.inl t) v := by
  classical
  let P (n : ℕ) := ∃ a : VertexIndex t.1, vertexDepth t.1 a = n ∧
    blobProjection (.inl t) (vertexIndexEquiv t a) = blobProjection (.inl t) v
  have hExists : ∃ n, P n := ⟨_,_,rfl,congrArg (blobProjection (.inl t))
    ((vertexIndexEquiv t).apply_symm_apply v)⟩
  obtain ⟨u,hu,hComponent⟩ := Nat.find_spec hExists
  rcases u with ⟨⟩ | i
  · exact (hRoot hComponent).elim
  have hCut : parentCut t i := by
    refine ⟨parentPaired t i,?_⟩
    by_contra hNo
    have hEq : blobProjection (.inl t) (vertexIndexEquiv t (parentIndex t.1 i)) =
        blobProjection (.inl t) (vertexIndexEquiv t (.inr i)) :=
      (blobProjection_eq_iff _ _ _).mpr
        (Relation.EqvGen.rel _ _ ⟨parentPort t.1 i,0,parentPaired t i,hNo⟩)
    have hLess : vertexDepth t.1 (parentIndex t.1 i) < Nat.find hExists := by
      rw [← hu]
      exact parentDepth_lt t.1 i
    exact (Nat.find_min hExists hLess) ⟨_,rfl,hEq.trans hComponent⟩
  refine ⟨i,⟨hCut,hComponent⟩,?_⟩
  rintro j ⟨hj,hSame⟩
  have hBranch (a b : NodeIndex t.1) (hA : parentCut t a)
      (hAB : blobProjection (.inl t) (vertexIndexEquiv t (.inr a)) =
        blobProjection (.inl t) (vertexIndexEquiv t (.inr b))) :
      nodeAddress t.1 a <+: nodeAddress t.1 b := by
    have h := blocked_branch_component t a hA hAB
    simp only [Equiv.symm_apply_apply] at h
    obtain ⟨p,hp,hPrefix⟩ := h.mp ⟨_,rfl,List.prefix_rfl⟩
    have hp' : nodeAddress t.1 b = p := Option.some.inj hp
    simpa only [← hp'] using hPrefix
  have h₁ := hBranch i j hCut (hComponent.trans hSame.symm)
  have h₂ := hBranch j i hj (hSame.trans hComponent.symm)
  exact nodeAddress_injective t.1 (h₂.eq_of_length_le h₁.length_le)

/-- A physical incoming leaf with a cut incident edge is its original
singleton component. The assertion uses the actual component quotient. -/
theorem rootLeaf_component_singleton_of_cut (t : FiniteTree)
    (h : parentCut t (nodeRootIndex t.1)) (v : Vertex (.inl t))
    (hv : blobProjection (.inl t) v = blobProjection (.inl t) (vertexIndexEquiv t (.inl ()))) :
    v = vertexIndexEquiv t (.inl ()) := by
  obtain ⟨a,rfl⟩ := (vertexIndexEquiv t).surjective v
  cases a with
  | inl u =>
    cases u
    rfl
  | inr a =>
    have hBranch := blocked_branch_component t (nodeRootIndex t.1) h hv
    simp only [Equiv.symm_apply_apply] at hBranch
    have hIn : inBranch t.1 (nodeRootIndex t.1) (.inr a) := by
      refine ⟨nodeAddress t.1 a,rfl,?_⟩
      rw [nodeRoot_address]
      exact List.nil_prefix
    obtain ⟨q,hq,_⟩ := hBranch.mp hIn
    cases hq

end WP.V5.Brownian.BC.FiniteForestCoding
