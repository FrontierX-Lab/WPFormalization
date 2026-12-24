import Papers.WP.Proof.Local.GenuineCutModuli.DescriptorPantsRefinement

/-! Connectivity and Euler type of the original labelled refinement. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 700000

open Set Function
open scoped BigOperators

namespace WP.External.MulticurveCutData

variable {n r : ℕ} (D : MulticurveCutData n r) {k : Fin D.components → ℕ}
  (T : ∀ c, MulticurveCutData (D.boundaryCount c) (k c))

local notation "C" => D.refineByChildren T
local notation "V" => D.childVertexIndex T
local notation "adj" => (C).AdjacentWithin Finset.univ

private theorem refine_child_adjacent (c : Fin D.components)
    {v w : Fin (T c).components}
    (h : (T c).AdjacentWithin Finset.univ v w) :
    (adj) ((V) ⟨c,v⟩) ((V) ⟨c,w⟩) := by
  obtain ⟨_,_,e,h | h⟩ := h
  · refine ⟨Finset.mem_univ _,Finset.mem_univ _,D.refineInsideEdge ⟨c,e⟩,Or.inl ?_⟩
    exact ⟨(D.refineByChildren_inside_edge T c e 0).trans (congrArg ((V) ∘ Sigma.mk c) h.1),
      (D.refineByChildren_inside_edge T c e 1).trans (congrArg ((V) ∘ Sigma.mk c) h.2)⟩
  · refine ⟨Finset.mem_univ _,Finset.mem_univ _,D.refineInsideEdge ⟨c,e⟩,Or.inr ?_⟩
    exact ⟨(D.refineByChildren_inside_edge T c e 1).trans (congrArg ((V) ∘ Sigma.mk c) h.1),
      (D.refineByChildren_inside_edge T c e 0).trans (congrArg ((V) ∘ Sigma.mk c) h.2)⟩

private theorem refine_child_path (c : Fin D.components) (h : (T c).ConnectedWithin Finset.univ)
    (v w : Fin (T c).components) :
    Relation.ReflTransGen (adj) ((V) ⟨c,v⟩) ((V) ⟨c,w⟩) := by
  have h' := h.2 v (Finset.mem_univ _) w (Finset.mem_univ _)
  induction h' with
  | refl => exact .refl
  | tail _ hStep ih => exact .tail ih (D.refine_child_adjacent T c hStep)

private theorem refine_kept_edge_vertex (e : Fin r) (s : Fin 2) :
    ∃ z : Fin (T (D.edgeVertex (e,s))).components,
      (V) ⟨D.edgeVertex (e,s),z⟩ = (C).edgeVertex (D.refineKeepEdges e,s) := by
  let u := (V).symm ((C).edgeVertex (D.refineKeepEdges e,s))
  have he : u.1 = D.edgeVertex (e,s) := D.refineByChildren_kept_parent T e s
  let x : Fin (T (D.edgeVertex (e,s))).components := he ▸ u.2
  refine ⟨x,?_⟩
  have hu : (⟨D.edgeVertex (e,s),x⟩ : D.ChildVertices T) = u := Sigma.ext he.symm (by
    change HEq (he ▸ u.2) u.2
    exact eqRec_heq (φ := fun c : Fin D.components => Fin (T c).components) he u.2)
  rw [hu]
  exact (V).apply_symm_apply _

private theorem refine_parent_step (hT : ∀ c, (T c).ConnectedWithin Finset.univ)
    {a b : Fin D.components} (h : D.AdjacentWithin Finset.univ a b)
    (v : Fin (T a).components) (w : Fin (T b).components) :
    Relation.ReflTransGen (adj) ((V) ⟨a,v⟩) ((V) ⟨b,w⟩) := by
  obtain ⟨_,_,e,h | h⟩ := h
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨u,hu⟩ := D.refine_kept_edge_vertex T e 0
    obtain ⟨t,ht⟩ := D.refine_kept_edge_vertex T e 1
    have hMid : (adj) ((V) ⟨_,u⟩) ((V) ⟨_,t⟩) :=
      ⟨Finset.mem_univ _,Finset.mem_univ _,D.refineKeepEdges e,Or.inl ⟨hu.symm,ht.symm⟩⟩
    exact ((D.refine_child_path T _ (hT _) v u).tail hMid).trans
      (D.refine_child_path T _ (hT _) t w)
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨u,hu⟩ := D.refine_kept_edge_vertex T e 1
    obtain ⟨t,ht⟩ := D.refine_kept_edge_vertex T e 0
    have hMid : (adj) ((V) ⟨_,u⟩) ((V) ⟨_,t⟩) :=
      ⟨Finset.mem_univ _,Finset.mem_univ _,D.refineKeepEdges e,Or.inr ⟨hu.symm,ht.symm⟩⟩
    exact ((D.refine_child_path T _ (hT _) v u).tail hMid).trans
      (D.refine_child_path T _ (hT _) t w)

/-- Refining every original vertex by a connected actual child diagram
keeps the whole labelled diagram connected. -/
theorem refineByChildren_connected (hD : D.ConnectedWithin Finset.univ)
    (hT : ∀ c, (T c).ConnectedWithin Finset.univ) : (C).ConnectedWithin Finset.univ := by
  obtain ⟨c,_⟩ := hD.1
  obtain ⟨v,_⟩ := (hT c).1
  refine ⟨⟨(V) ⟨c,v⟩,Finset.mem_univ _⟩,?_⟩
  intro x _ y _
  obtain ⟨⟨a,p⟩,rfl⟩ := (V).surjective x
  obtain ⟨⟨b,q⟩,rfl⟩ := (V).surjective y
  have h := hD.2 a (Finset.mem_univ _) b (Finset.mem_univ _)
  have step (b : Fin D.components) (hb : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) a b) :
      ∀ y : Fin (T b).components, Relation.ReflTransGen (adj) ((V) ⟨a,p⟩) ((V) ⟨b,y⟩) := by
    induction hb with
    | refl => exact D.refine_child_path T a (hT a) p
    | @tail c' b' _ hStep ih =>
      intro q
      obtain ⟨z,_⟩ := (hT c').1
      exact (ih z).trans (D.refine_parent_step T hT hStep z q)
  exact step b h q

/-- A refinement by three-ended genus-zero child pieces has exactly
three ends and genus zero at every refined vertex. -/
theorem refineByChildren_pants (h : ∀ c v, (T c).genus v = 0 ∧ (T c).boundaryCount v = 3)
    (v : Fin (C).components) : (C).genus v = 0 ∧ (C).boundaryCount v = 3 := by
  obtain ⟨⟨c,u⟩,rfl⟩ := (V).surjective v
  refine ⟨?_,(D.refineByChildren_boundary_count T c u).trans (h c u).2⟩
  change (T (((V).symm ((V) ⟨c,u⟩)).1)).genus (((V).symm ((V) ⟨c,u⟩)).2) = 0
  rw [Equiv.symm_apply_apply]
  exact (h c u).1

/-- The refinement of an admissible parent by original three-ended
genus-zero children preserves the full original Euler type. -/
theorem refineByChildren_pants_euler {g : ℕ}
    (hD : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (hLocal : ∀ c, k c + 1 = D.genus c + (T c).components)
    (hZero : ∀ c v, (T c).genus v = 0) :
    (∑ v : Fin (C).components, (C).genus v) +
        (r + Fintype.card (D.ChildEdges (k := k))) + 1 = g + (C).components := by
  have hZero' (v : Fin (C).components) : (C).genus v = 0 :=
    hZero ((V).symm v).1 ((V).symm v).2
  simp_rw [hZero', Finset.sum_const_zero,zero_add]
  change r + Fintype.card (D.ChildEdges (k := k)) + 1 = g + Fintype.card (D.ChildVertices T)
  rw [Fintype.card_sigma,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := congrArg (fun x : Fin D.components → ℕ => ∑ c, x c) (funext hLocal)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Fintype.card_fin,Finset.card_univ,smul_eq_mul,mul_one] at h
  omega

end WP.External.MulticurveCutData
