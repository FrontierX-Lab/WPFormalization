import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootInclusion
import Papers.WP.Proof.External.MulticurveRestrictionGeometry
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootEdgeLabels

/-! Actual component containment under forgetting several labelled cuts, with
the original retained cuffs and parallel sides kept during the identification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

namespace WP.V5.EndpointCuts

open Set Finset WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical.ShortConfiguration

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r q : ℕ} {X : G.Moduli g n (fun _ => 0)} (ι : Fin q ↪ Fin r)
  {f : Fin r → H.Primitive g n X} {p : T.Orbit g n r} {o : T.Orbit g n q}
  (hp : T.orbitMem p X f) (ho : T.orbitMem o X (f ∘ ι))

local notation "B" => A.model g n X
local notation "D" => T.cut p
local notation "E" => T.cut o
local notation "F" => Cuts.cut p X f hp
local notation "Q" => Cuts.cut o X (f ∘ ι) ho

private theorem actual_piece_interior_nonempty
    {k : ℕ} {a : T.Orbit g n k} {τ : Fin k → H.Primitive g n X} {hτ : T.orbitMem a X τ}
    (R : CutComponentRealization A T a X τ hτ) (c : Fin (T.cut a).components) :
    (pruningPieceInterior R c).Nonempty := by
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe (R.componentEquiv.symm c)
  refine ⟨x.val,?_⟩
  rw [pruningPieceInterior,R.image_eq]
  exact ⟨x.property,(congrArg R.componentEquiv hx).trans (R.componentEquiv.apply_symm_apply c)⟩

private theorem actual_piece_interior_in_cut
    {k : ℕ} {a : T.Orbit g n k} {τ : Fin k → H.Primitive g n X} {hτ : T.orbitMem a X τ}
    (R : CutComponentRealization A T a X τ hτ) (c : Fin (T.cut a).components) :
    pruningPieceInterior R c ⊆ cutComplement A τ := by
  intro x hx
  rw [pruningPieceInterior,R.image_eq] at hx
  exact hx.choose

private theorem actual_piece_interior_labels_eq
    {k : ℕ} {a : T.Orbit g n k} {τ : Fin k → H.Primitive g n X} {hτ : T.orbitMem a X τ}
    (R : CutComponentRealization A T a X τ hτ) {c d : Fin (T.cut a).components}
    {x : (B).surface.Point} (hc : x ∈ pruningPieceInterior R c) (hd : x ∈ pruningPieceInterior R d) : c = d := by
  rw [pruningPieceInterior,R.image_eq] at hc hd
  exact hc.choose_spec.symm.trans hd.choose_spec

private theorem actualParent_unique (a : Fin (D).components) :
    ∃! c : Fin (E).components, pruningPieceInterior F a ⊆ pruningPieceInterior Q c := by
  apply cut_realization_unique_piece Q _ (actual_piece_interior_nonempty F a) ((F).piece a).image_connected
  intro x hx i
  exact actual_piece_interior_in_cut F a hx (ι i)

/-- The original coarse component containing an actual refined component. -/
def actualRefinementParent (a : Fin (D).components) : Fin (E).components :=
  (actualParent_unique AC Cuts ι hp ho a).exists.choose

theorem actualRefinementParent_subset (a : Fin (D).components) :
    pruningPieceInterior F a ⊆ pruningPieceInterior Q (actualRefinementParent AC Cuts ι hp ho a) :=
  (actualParent_unique AC Cuts ι hp ho a).exists.choose_spec

/-- Either physical side of a cuff belongs to the same coarse component
as the interior of the deleted cuff itself. -/
private theorem actualParent_deleted_edge_eq (e : Fin r) (he : e ∉ range ι) :
    actualRefinementParent AC Cuts ι hp ho ((D).edgeVertex (e,0)) =
      actualRefinementParent AC Cuts ι hp ho ((D).edgeVertex (e,1)) := by
  obtain ⟨x,hx⟩ := primitive_trace_nonempty B (A.primitiveEquiv g n X (f e))
  have hxC : x ∈ cutComplement A (f ∘ ι) := by
    intro i hi
    have hn : e ≠ ι i := fun h => he ⟨i,h.symm⟩
    have hdis := (AC.disjoint_iff g n X _ _ ((T.orbit_injective p X f hp).ne hn)).mp
      (T.orbit_disjoint p X f hp e (ι i) hn)
    exact Set.disjoint_left.mp hdis hx hi
  have hxV (j : Fin 2) : x ∈ pruningPieceInterior Q
      (actualRefinementParent AC Cuts ι hp ho ((D).edgeVertex (e,j))) := by
    have hf : x ∈ frontier (pruningPieceInterior F ((D).edgeVertex (e,j))) :=
      (mem_pruningPiece_frontier (ho := hp) AC Cuts).mpr ⟨e,j,rfl,hx⟩
    have hc := closure_mono (actualRefinementParent_subset AC Cuts ι hp ho _) (frontier_subset_closure hf)
    rw [closure_eq_self_union_frontier] at hc
    refine hc.resolve_right ?_
    intro hfront
    obtain ⟨i,_,_,hi⟩ := (mem_pruningPiece_frontier (ho := ho) AC Cuts).mp hfront
    exact hxC i hi
  exact actual_piece_interior_labels_eq Q (hxV 0) (hxV 1)

/-- This geometric parent map factors through every allowed gluing, because
all steps in its deleted-edge fibres are physical simultaneous attachments. -/
private theorem actualParent_factors (R : (D).Gluing ι E) :
    ∃ σ : Fin (E).components → Fin (E).components,
      ∀ a, actualRefinementParent AC Cuts ι hp ho a = σ (R.vertexMap a) := by
  let m := actualRefinementParent AC Cuts ι hp ho
  have hmap {a b : Fin (D).components} (hr : Relation.ReflTransGen ((D).DeletedAdjacent ι) a b) :
      m a = m b := by
    induction hr with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨e,he,h | h⟩ := hstep
      · exact ih.trans (h.1 ▸ h.2 ▸ actualParent_deleted_edge_eq AC Cuts ι hp ho e he)
      · exact ih.trans (h.1 ▸ h.2 ▸ (actualParent_deleted_edge_eq AC Cuts ι hp ho e he).symm)
  exact ⟨fun c => m ((R.vertex_surjective c).choose),fun a =>
    hmap (R.fiber_connected _ _ (R.vertex_surjective (R.vertexMap a)).choose_spec.symm)⟩

/-- Each physical side of each retained cuff is approached by a finely
cut component whose true parent is its original coarse component. -/
theorem actualRefinementParent_retained_half_side (i : Fin q) (s : Fin 2) :
    ∃ j : Fin 2, actualRefinementParent AC Cuts ι hp ho ((D).edgeVertex (ι i,j)) = (E).edgeVertex (i,s) := by
  classical
  let c := (E).edgeVertex (i,s)
  let m := actualRefinementParent AC Cuts ι hp ho
  let U := pruningPieceInterior Q c
  let V : Finset (Fin (D).components) := Finset.univ.filter (fun a => m a = c)
  let deleted : Finset (Fin r) := Finset.univ.filter (fun e => e ∉ range ι)
  let W := ⋃ e ∈ deleted, pruningTrace A f e
  obtain ⟨x,hx⟩ := primitive_trace_nonempty B (A.primitiveEquiv g n X (f (ι i)))
  have hxF : x ∈ frontier U := (mem_pruningPiece_frontier (ho := ho) AC Cuts).mpr ⟨i,s,rfl,hx⟩
  have hxW : x ∉ W := by
    intro h
    obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp h
    have hn : ι i ≠ e := fun h => (Finset.mem_filter.mp he).2 ⟨i,h⟩
    have hdis := (AC.disjoint_iff g n X _ _ ((T.orbit_injective p X f hp).ne hn)).mp
      (T.orbit_disjoint p X f hp (ι i) e hn)
    exact Set.disjoint_left.mp hdis hx hxe
  have hW : IsClosed W := (deleted.finite_toSet.isCompact_biUnion (fun e _ =>
    WP.Critical.PantsCluster.primitive_trace_isCompact B (A.primitiveEquiv g n X (f e)))).isClosed
  have hxCl : x ∈ closure (U ∩ Wᶜ) := hW.isOpen_compl.closure_inter ⟨frontier_subset_closure hxF,hxW⟩
  have hsub : U ∩ Wᶜ ⊆ pruningBlock F V := by
    intro y hy
    have hyQ := actual_piece_interior_in_cut Q c hy.1
    have hyF : y ∈ cutComplement A f := by
      intro e he
      by_cases he' : e ∈ range ι
      · obtain ⟨i,rfl⟩ := he'
        exact hyQ i he
      · exact hy.2 (mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩,he⟩)
    let a := (F).componentEquiv (ConnectedComponents.mk ⟨y,hyF⟩)
    have ha : y ∈ pruningPieceInterior F a := by
      rw [pruningPieceInterior,(F).image_eq]
      exact ⟨hyF,rfl⟩
    have he : m a = c := actual_piece_interior_labels_eq Q (actualRefinementParent_subset AC Cuts ι hp ho a ha) hy.1
    exact mem_iUnion₂.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,subset_closure ha⟩
  have hxV := closure_minimal hsub (isClosed_pruningBlock F V) hxCl
  obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hxV
  have hxA : x ∈ frontier (pruningPieceInterior F a) := by
    rw [closure_eq_self_union_frontier] at hxa
    exact hxa.resolve_left (fun h => actual_piece_interior_in_cut F a h (ι i) hx)
  obtain ⟨e,j,hj,hxe⟩ := (mem_pruningPiece_frontier (ho := hp) AC Cuts).mp hxA
  have he : e = ι i := by
    by_contra hn
    have hdis := (AC.disjoint_iff g n X _ _ ((T.orbit_injective p X f hp).ne hn)).mp
      (T.orbit_disjoint p X f hp e (ι i) hn)
    exact Set.disjoint_left.mp hdis hxe hx
  subst e
  exact ⟨j,hj ▸ (Finset.mem_filter.mp ha).2⟩

/-- The actual physical parent map shares the gluing fibres and repairs any
coarse relabelling while fixing the unordered pair at each retained cuff. -/
theorem actual_refinement_factors_preserving_retained_labels (R : (D).Gluing ι E) :
    ∃ σ : Fin (E).components → Fin (E).components,
      (∀ a, actualRefinementParent AC Cuts ι hp ho a = σ (R.vertexMap a)) ∧
      ∀ i : Fin q,
        (σ ((E).edgeVertex (i,0)) = (E).edgeVertex (i,0) ∧
          σ ((E).edgeVertex (i,1)) = (E).edgeVertex (i,1)) ∨
        (σ ((E).edgeVertex (i,0)) = (E).edgeVertex (i,1) ∧
          σ ((E).edgeVertex (i,1)) = (E).edgeVertex (i,0)) := by
  obtain ⟨σ,hσ⟩ := actualParent_factors AC Cuts ι hp ho R
  refine ⟨σ,hσ,?_⟩
  intro i
  have hlabel (s : Fin 2) : ∃ j : Fin 2, σ ((E).edgeVertex (i,j)) = (E).edgeVertex (i,s) := by
    obtain ⟨j,hj⟩ := actualRefinementParent_retained_half_side AC Cuts ι hp ho i s
    rw [hσ] at hj
    refine ⟨if R.flip i then j.rev else j,?_⟩
    rw [R.edge_eq]
    cases R.flip i <;> simp only [Bool.false_eq_true,↓reduceIte,Fin.rev_rev] <;> exact hj
  by_cases he : (E).edgeVertex (i,0) = (E).edgeVertex (i,1)
  · obtain ⟨j,hj⟩ := hlabel 0
    have h : σ ((E).edgeVertex (i,0)) = (E).edgeVertex (i,0) := by
      fin_cases j
      · exact hj
      · change σ ((E).edgeVertex (i,1)) = (E).edgeVertex (i,0) at hj
        rwa [←he] at hj
    exact Or.inl ⟨h,by simpa only [←he] using h⟩
  · obtain ⟨j,hj⟩ := hlabel 0
    obtain ⟨k,hk⟩ := hlabel 1
    fin_cases j <;> fin_cases k
    · exact (he (hj.symm.trans hk)).elim
    · exact Or.inl ⟨hj,hk⟩
    · exact Or.inr ⟨hk,hj⟩
    · exact (he (hj.symm.trans hk)).elim


/-- The actual physical parents and any recorded gluing have exactly the
same fibers. This also holds when the coarse graph has one or two
vertices and its labels alone cannot fix the names of the vertices. -/
theorem actual_refinement_parent_eq_iff_gluing (R : (D).Gluing ι E)
    (a b : Fin (D).components) :
    actualRefinementParent AC Cuts ι hp ho a = actualRefinementParent AC Cuts ι hp ho b ↔
      R.vertexMap a = R.vertexMap b := by
  obtain ⟨σ,hσ,hLabels⟩ := actual_refinement_factors_preserving_retained_labels AC Cuts ι hp ho R
  have hSurj : Function.Surjective σ := by
    intro c
    have hImage (d : Fin (E).components)
        (h : Relation.ReflTransGen ((E).AdjacentWithin univ) (σ c) d) : ∃ a, σ a = d := by
      induction h with
      | refl => exact ⟨c,rfl⟩
      | tail _ hstep _ =>
        obtain ⟨_,_,e,he | he⟩ := hstep
        · rcases hLabels e with hh | hh
          · exact ⟨(E).edgeVertex (e,1),hh.2.trans he.2⟩
          · exact ⟨(E).edgeVertex (e,0),hh.1.trans he.2⟩
        · rcases hLabels e with hh | hh
          · exact ⟨(E).edgeVertex (e,0),hh.1.trans he.2⟩
          · exact ⟨(E).edgeVertex (e,1),hh.2.trans he.2⟩
    exact hImage c ((T.cut_connected o).2 (σ c) (mem_univ _) c (mem_univ _))
  rw [hσ,hσ,(Finite.injective_iff_surjective.mpr hSurj).eq_iff]

/-- If the coarse labelled graph has at least three vertices, its actual
fine-to-coarse containment is exactly the original gluing vertex map.
Parallel retained cuffs and loops are allowed. -/
theorem actual_refined_component_subset_gluing_vertex
    (R : (D).Gluing ι E) (hCard : 3 ≤ (E).components) (a : Fin (D).components) :
    pruningPieceInterior F a ⊆ pruningPieceInterior Q (R.vertexMap a) := by
  obtain ⟨σ,hσ,hLabels⟩ := actual_refinement_factors_preserving_retained_labels AC Cuts ι hp ho R
  have hId := labelled_incidence_map_eq_of_three_vertices E (T.cut_connected o) hCard σ hLabels
  have h := actualRefinementParent_subset AC Cuts ι hp ho a
  rw [hσ a,hId] at h
  exact h

end WP.V5.EndpointCuts
