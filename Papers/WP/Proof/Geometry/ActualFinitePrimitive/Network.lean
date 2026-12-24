import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Breaks

/-! A TRUE finite geodesic network for an arbitrary injective finite primitive
catalogue. Nonsimple members, original labels, loops and multiple edges are
retained. No uniform self/mutual crossing count is claimed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical BigOperators
namespace WP.V5.Stage1.FinitePrimitive
open Set Finset WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (γ : Fin r → B.curves.Primitive)
    (hinj : Function.Injective γ)

def familyVertices : Finset B.surface.Point :=
  univ.biUnion (fun i => (familyBreaks B hc l γ hinj i).image (curveParam B (γ i)))

lemma family_start_vertex (e : FamilyEdge B hc l γ hinj) :
    curveParam B (γ e.1) (familyStart B hc l γ hinj e) ∈ familyVertices B hc l γ hinj :=
  mem_biUnion.mpr ⟨e.1, mem_univ _, mem_image.mpr ⟨_, subdivision_start_mem _ e.2, rfl⟩⟩

lemma family_end_vertex (e : FamilyEdge B hc l γ hinj) :
    curveParam B (γ e.1) (familyEnd B hc l γ hinj e) ∈ familyVertices B hc l γ hinj := by
  apply mem_biUnion.mpr
  refine ⟨e.1, mem_univ _, ?_⟩
  unfold familyEnd subdivisionEnd
  split_ifs with hn
  · exact mem_image.mpr ⟨_, (familyBreaks B hc l γ hinj e.1).orderEmbOfFin_mem rfl _, rfl⟩
  · have he := curveParam_periodic B (γ e.1) 0
    rw [zero_add] at he
    rw [he]
    exact mem_image.mpr ⟨0, zero_mem_familyBreaks B hc l γ hinj e.1, rfl⟩

lemma family_interior_avoids_vertices (e : FamilyEdge B hc l γ hinj) :
    Disjoint (curveParam B (γ e.1) '' Ioo (familyStart B hc l γ hinj e) (familyEnd B hc l γ hinj e))
      (familyVertices B hc l γ hinj : Set B.surface.Point) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s, hs, rfl⟩ hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨t, ht, he⟩ := mem_image.mp hi
  by_cases htriv : e.1 = i ∧ s = t
  · have hsb : s ∈ familyBreaks B hc l γ hinj e.1 := by simpa only [htriv.1, htriv.2] using ht
    exact subdivision_no_breakpoint_inside _ _ e.2 hsb hs
  · have hneq : e.1 ≠ i ∨ s ≠ t := by tauto
    have hsP := family_interval_subset B hc l γ hinj e ⟨hs.1.le, hs.2⟩
    have htP := familyBreaks_mem_period B hc l γ hinj i ht
    exact subdivision_no_breakpoint_inside _ _ e.2
      (contact_mem_familyBreaks B hc l γ hinj hsP htP hneq he.symm) hs

lemma family_interiors_disjoint (e f : FamilyEdge B hc l γ hinj) (hef : e ≠ f) :
    Disjoint (curveParam B (γ e.1) '' Ioo (familyStart B hc l γ hinj e) (familyEnd B hc l γ hinj e))
      (curveParam B (γ f.1) '' Ioo (familyStart B hc l γ hinj f) (familyEnd B hc l γ hinj f)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s, hs, he⟩ ⟨t, ht, hte⟩
  have hsP := family_interval_subset B hc l γ hinj e ⟨hs.1.le, hs.2⟩
  have htP := family_interval_subset B hc l γ hinj f ⟨ht.1.le, ht.2⟩
  by_cases hi : e.1 = f.1
  · rcases e with ⟨i, j⟩
    rcases f with ⟨i', j'⟩
    dsimp at hi
    subst i'
    have hst : s = t := by
      by_contra hne
      exact subdivision_no_breakpoint_inside _ _ j
        (contact_mem_familyBreaks B hc l γ hinj hsP htP (Or.inr hne) (he.trans hte.symm)) hs
    subst t
    have hjj : j = j' := subdivision_interval_unique _ _ ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩
    subst j'
    exact hef rfl
  · exact subdivision_no_breakpoint_inside _ _ e.2
      (contact_mem_familyBreaks B hc l γ hinj hsP htP (Or.inl hi) (he.trans hte.symm)) hs

/-- Literal realized graph of the whole finite original primitive catalogue. -/
def actualFamilyNetwork : EmbeddedNetwork.{u,0} B.surface.Point where
  vertices := familyVertices B hc l γ hinj
  Edge := FamilyEdge B hc l γ hinj
  edgeFinite := show Fintype (Σ i : Fin r, Fin (familyBreaks B hc l γ hinj i).card) from inferInstance
  start := familyStart B hc l γ hinj
  finish := familyEnd B hc l γ hinj
  curve e := curveParam B (γ e.1)
  interval_pos := family_start_lt_end B hc l γ hinj
  lipschitz e := curveParam_lipschitz B (γ e.1)
  start_vertex := family_start_vertex B hc l γ hinj
  finish_vertex := family_end_vertex B hc l γ hinj
  interval_injective := family_interval_injective B hc l γ hinj
  interior_avoids := family_interior_avoids_vertices B hc l γ hinj
  interiors_disjoint := family_interiors_disjoint B hc l γ hinj
  vertices_covered p hp := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨t, ht, he⟩ := mem_image.mp hi
    let j := ((familyBreaks B hc l γ hinj i).orderIsoOfFin rfl).symm ⟨t, ht⟩
    have hj : subdivisionStart (familyBreaks B hc l γ hinj i) j = t :=
      congrArg Subtype.val (((familyBreaks B hc l γ hinj i).orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
    refine ⟨⟨i, j⟩, ?_⟩
    change curveParam B (γ i) (subdivisionStart (familyBreaks B hc l γ hinj i) j) = p
    rw [hj]
    exact he

/-- No new points or missing original traces in the actual network support. -/
theorem actualFamilyNetwork_support :
    (actualFamilyNetwork B hc l γ hinj).support = ⋃ i, B.curves.trace (γ i) := by
  ext p
  constructor
  · intro hp
    obtain ⟨e, t, _, he⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨e.1, _, mem_range_self t, he⟩
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨t, ht, he⟩ := trace_has_period_parameter B (γ i) p hi
    obtain ⟨j, hj⟩ := subdivision_covers _ (familyBreaks B hc l γ hinj i)
      (zero_mem_familyBreaks B hc l γ hinj i) ht
    exact mem_iUnion.mpr ⟨⟨i, j⟩, t, ⟨hj.1, hj.2.le⟩, he⟩

/-- Every original physical primitive period is counted exactly once. -/
theorem actualFamilyNetwork_total_length :
    (∑ e : (actualFamilyNetwork B hc l γ hinj).Edge,
      ((actualFamilyNetwork B hc l γ hinj).finish e - (actualFamilyNetwork B hc l γ hinj).start e)) =
      ∑ i, B.curves.length (γ i) := by
  change (∑ e : Σ i : Fin r, Fin (familyBreaks B hc l γ hinj i).card,
    (familyEnd B hc l γ hinj e - familyStart B hc l γ hinj e)) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact subdivision_total_length (B.curves.length (γ i)) (familyBreaks B hc l γ hinj i)
    (zero_mem_familyBreaks B hc l γ hinj i) (fun _ ht => (familyBreaks_mem_period B hc l γ hinj i ht).1)

/-- Every edge is a literal original projected complete unit-speed geodesic. -/
theorem actualFamilyNetwork_axis :
    ∀ e : (actualFamilyNetwork B hc l γ hinj).Edge, ∃ a : ℝ → ℍ, Isometry a ∧
      ∀ t, (actualFamilyNetwork B hc l γ hinj).curve e t = B.surface.project (a t) := by
  intro e
  exact ⟨(B.curves.representative (γ e.1)).axis, (B.curves.representative (γ e.1)).isometry, fun _ => rfl⟩

end WP.V5.Stage1.FinitePrimitive
