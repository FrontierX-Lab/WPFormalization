import Papers.WP.Proof.Local.GenuineCutModuli.DescriptorRefinedConnectivity
import Papers.WP.Proof.Local.GenuineCutModuli.CutGluingUniqueness

/-! Gluing the internal child cuts recovers the exact original labelled
parent cut data, including both incidences at every retained cuff. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped BigOperators

namespace WP.External.MulticurveCutData

variable {n r : ℕ} (D : MulticurveCutData n r) {k : Fin D.components → ℕ}
  (T : ∀ c, MulticurveCutData (D.boundaryCount c) (k c))

local notation "C" => D.refineByChildren T
local notation "V" => (D.childVertexIndex T : D.ChildVertices T ≃ Fin (C).components)
local notation "I" => D.refineKeepEdges (k := k)

private theorem refineInsideEdge_not_mem_kept (e : D.ChildEdges (k := k)) :
    D.refineInsideEdge e ∉ range (I) := by
  rintro ⟨i,he⟩
  have h := congrArg (D.refinedEdgeIndex (k := k)) he
  rw [D.refinedEdgeIndex_keep,D.refinedEdgeIndex_inside] at h
  cases h

private theorem refine_deleted_edge_exists
    (i : Fin (r + Fintype.card (D.ChildEdges (k := k)))) (h : i ∉ range (I)) :
    ∃ e : D.ChildEdges (k := k), D.refineInsideEdge e = i := by
  rcases hi : D.refinedEdgeIndex (k := k) i with j | e
  · refine False.elim (h ⟨j,(D.refinedEdgeIndex (k := k)).injective ?_⟩)
    rw [D.refinedEdgeIndex_keep,hi]
  · exact ⟨e,(D.refinedEdgeIndex (k := k)).injective (by rw [D.refinedEdgeIndex_inside,hi])⟩

private theorem refine_within_child_deleted_path (c : Fin D.components)
    (h : (T c).ConnectedWithin Finset.univ) (v w : Fin (T c).components) :
    Relation.ReflTransGen ((C).DeletedAdjacent (I)) ((V) ⟨c,v⟩) ((V) ⟨c,w⟩) := by
  have h' := h.2 v (Finset.mem_univ _) w (Finset.mem_univ _)
  induction h' with
  | refl => exact .refl
  | tail _ hStep ih =>
    obtain ⟨_,_,e,h | h⟩ := hStep
    · refine ih.tail ⟨D.refineInsideEdge ⟨c,e⟩,D.refineInsideEdge_not_mem_kept ⟨c,e⟩,Or.inl ?_⟩
      exact ⟨(D.refineByChildren_inside_edge T c e 0).trans (congrArg ((V) ∘ Sigma.mk c) h.1),
        (D.refineByChildren_inside_edge T c e 1).trans (congrArg ((V) ∘ Sigma.mk c) h.2)⟩
    · refine ih.tail ⟨D.refineInsideEdge ⟨c,e⟩,D.refineInsideEdge_not_mem_kept ⟨c,e⟩,Or.inr ?_⟩
      exact ⟨(D.refineByChildren_inside_edge T c e 1).trans (congrArg ((V) ∘ Sigma.mk c) h.1),
        (D.refineByChildren_inside_edge T c e 0).trans (congrArg ((V) ∘ Sigma.mk c) h.2)⟩

/-- The internal child edges contract to the original parent vertices
and recover their original genera by the actual child Euler equations. -/
def refineByChildren_gluing
    (hT : ∀ c, (T c).ConnectedWithin Finset.univ)
    (hEuler : ∀ c, (∑ v : Fin (T c).components, (T c).genus v) + k c + 1 =
      D.genus c + (T c).components) :
    (C).Gluing (I) D := by
  classical
  let p (v : Fin (C).components) := ((V).symm v).1
  have hp (c : Fin D.components) (v : Fin (T c).components) : p ((V) ⟨c,v⟩) = c :=
    congrArg Sigma.fst ((V).symm_apply_apply ⟨c,v⟩)
  refine ⟨p,?_,fun _ => false,?_,?_,?_,?_,?_⟩
  · intro c
    obtain ⟨v,_⟩ := (hT c).1
    exact ⟨(V) ⟨c,v⟩,hp c v⟩
  · intro j
    exact (D.refineByChildren_cusp_parent T j).symm
  · intro e j
    exact (D.refineByChildren_kept_parent T e j).symm
  · intro e he
    obtain ⟨⟨c,i⟩,rfl⟩ := D.refine_deleted_edge_exists e he
    rw [D.refineByChildren_inside_edge,D.refineByChildren_inside_edge,hp,hp]
  · intro v w he
    obtain ⟨⟨c,u⟩,rfl⟩ := (V).surjective v
    obtain ⟨⟨c',u'⟩,rfl⟩ := (V).surjective w
    rw [hp,hp] at he
    subst c'
    exact D.refine_within_child_deleted_path T c (hT c) u u'
  · intro c
    let A : Fin (T c).components ↪ Fin (C).components :=
      ⟨fun v => (V) ⟨c,v⟩,fun _ _ h => eq_of_heq ((Sigma.mk.inj_iff.mp ((V).injective h)).2)⟩
    let B : Fin (k c) ↪ Fin (r + Fintype.card (D.ChildEdges (k := k))) :=
      ⟨fun i => D.refineInsideEdge ⟨c,i⟩,fun i j h => by
        have hh := congrArg (D.refinedEdgeIndex (k := k)) h
        rw [D.refinedEdgeIndex_inside,D.refinedEdgeIndex_inside] at hh
        exact eq_of_heq ((Sigma.mk.inj_iff.mp (Sum.inr.inj hh)).2)⟩
    have hA : Finset.univ.filter (fun v => p v = c) = Finset.univ.map A := by
      ext v
      obtain ⟨⟨c',v'⟩,rfl⟩ := (V).surjective v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      rw [hp]
      constructor
      · rintro rfl
        exact ⟨v',rfl⟩
      · rintro ⟨w,hw⟩
        have hW : p (A w) = c := hp c w
        rwa [hw,hp] at hW
    have hB : Finset.univ.filter (fun i => i ∉ range (I) ∧ p ((C).edgeVertex (i,0)) = c) =
        Finset.univ.map B := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
      constructor
      · rintro ⟨hi,hc⟩
        obtain ⟨⟨c',i'⟩,rfl⟩ := D.refine_deleted_edge_exists i hi
        rw [D.refineByChildren_inside_edge,hp] at hc
        subst c'
        exact ⟨i',rfl⟩
      · rintro ⟨j,rfl⟩
        refine ⟨D.refineInsideEdge_not_mem_kept ⟨c,j⟩,?_⟩
        change p ((C).edgeVertex (D.refineInsideEdge ⟨c,j⟩,0)) = _
        rw [D.refineByChildren_inside_edge,hp]
    rw [hA,hB,Finset.card_map,Finset.card_map,Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,
      Finset.sum_map]
    have hGenus (v : Fin (T c).components) : (C).genus (A v) = (T c).genus v := by
      change (T (((V).symm ((V) ⟨c,v⟩)).1)).genus (((V).symm ((V) ⟨c,v⟩)).2) = _
      rw [Equiv.symm_apply_apply]
    simp only [hGenus]
    exact (hEuler c).symm

end WP.External.MulticurveCutData
