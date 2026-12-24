import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningChamberTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAtlasTileOverlap

/-! The original triangulation and the opened fundamental chambers are
closed, locally finite covers with their exact free-group addresses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open Common GraftDeterministic SideDevelopment VertexRoot FiniteForestGeometry
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicGaussBonnet

theorem old_fold_exterior_image {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (v : OpeningFoldIndex t) (s : Bool) :
    openingFoldExterior D 0 v s = (fun w : ℍ => D.chart v.val • w) ''
      developedSideExterior (if s then 1 else 2) := by
  classical
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv,hv,D.root_chart]
    have hi : (fun w : ℍ => (1 : PSL2) • w) = id := funext (fun _ => one_smul _ _)
    rw [hi,image_id]
    ext z
    cases s
    · change 0 * (z.re ^ 2 + z.im ^ 2) + z.re < 0 ↔ z ∈ developedSideExterior 2
      norm_num [developed_side_exterior_iff]
    · change 1 < z.re ↔ z ∈ developedSideExterior 1
      norm_num [developed_side_exterior_iff]
  · rw [openingFoldExterior,ite_eq_right hv]
    rfl

theorem old_developed_interior_in_chamber {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (w : Vertex (.inl t)) {z : ℍ} (hz : z ∈ developedTriangleInterior) :
    D.chart w • z ∈ openingPhysicalChamber D 0 := by
  apply (mem_openingPhysicalChamber_iff D 0 _).mpr
  intro v s he
  rw [old_fold_exterior_image] at he
  let j : Fin 3 := if s then 1 else 2
  obtain ⟨q,hq,hEq⟩ := he
  change D.chart v.val • q = D.chart w • z at hEq
  by_cases h : v.val = w
  · rw [h] at hEq
    have hqz := MulAction.injective (D.chart w) hEq
    subst q
    exact lt_asymm (show 0 < ((sideFrame j)⁻¹ • z).re from hz j) hq
  · have hj : j ≠ 0 := by unfold j; cases s <;> decide
    have hu := developed_exterior_inside_other_side hj hq
    exact disjoint_left.mp (actual_developed_terminal_region_avoids_tile D v.property h)
      ⟨q,hu,hEq⟩ ⟨z,hz,rfl⟩

theorem old_developed_tile_in_chamber {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (w : Vertex (.inl t)) {z : ℍ} (hz : z ∈ triangleRegion) :
    D.chart w • z ∈ openingPhysicalChamber D 0 := by
  have hSub : developedTriangleInterior ⊆
      (Homeomorph.smul (D.chart w)) ⁻¹' openingPhysicalChamber D 0 :=
    fun _ h => old_developed_interior_in_chamber D w h
  exact closure_minimal hSub ((isClosed_openingPhysicalChamber D 0).preimage
    (Homeomorph.smul (D.chart w)).continuous) (triangleRegion_subset_closure_developedInterior hz)

/-- Resolve a physical old deck element as a word of the exact terminal folds. -/
theorem old_opening_deck_word {t : FiniteTree} (R : FiniteRealization t)
    (g : Deck (actualGroup R.geometry.atlas R.geometry.holonomy)) :
    ∃ a, openingFoldHom R.geometry.atlas 0 a = (g : PSL2) := by
  change (g : PSL2) ∈ (openingFoldHom R.geometry.atlas 0).range
  rw [openingFoldGroup_zero_eq_old_holonomy]
  exact g.property

/-- Subordinate the original closed triangles to the zero-strength chamber. -/
def oldOpeningChamberAtlas (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    OpeningChamberAtlas R.geometry.atlas 0 where
  Index := Vertex (.inl t.val) × Deck (actualGroup R.geometry.atlas R.geometry.holonomy)
  cell := actualFiniteWPClosedTile t R
  covers := eq_univ_iff_forall.mpr fun z =>
    mem_iUnion.mpr ((actual_finite_wp_atlas_closed_cover t R).1 z)
  finite := (actual_finite_wp_atlas_closed_cover t R).2.1
  closed := (actual_finite_wp_atlas_closed_cover t R).2.2
  word a := (old_opening_deck_word R a.2).choose
  placed a := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨_,old_developed_tile_in_chamber R.geometry.atlas a.1 hz,?_⟩
    dsimp only
    rw [(old_opening_deck_word R a.2).choose_spec,actual_finite_wp_tile_placement]

private theorem opened_deck_word {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) (g : (openingFoldCoherentLift D d hd.le).group) :
    ∃ a, ∀ z : ℍ, openingFoldHom D d a • z = g • z := by
  let l := openingFoldCoherentLift D d hd.le
  have h := (l.equivalence g).property
  change (l.equivalence g : PSL2) ∈ (openingFoldHom D d).range at h
  obtain ⟨a,ha⟩ := h
  refine ⟨a,fun z => ?_⟩
  rw [ha,← l.projects g,mk_smul]
  rfl

/-- Use the actual closed lifted chambers for the positive parameter. -/
def positiveOpeningChamberAtlas (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    {d : ℝ} (hd : 0 < d) : OpeningChamberAtlas R.geometry.atlas d where
  Index := (openingFoldCoherentLift R.geometry.atlas d hd.le).group
  cell g := (fun z : ℍ => g • z) '' openingPhysicalChamber R.geometry.atlas d
  covers := actual_opening_physical_chambers_cover t R hd
  finite := actual_opening_physical_chambers_locallyFinite t R hd
  closed g := (Homeomorph.smul g).isClosedMap _ (isClosed_openingPhysicalChamber _ _)
  word g := (opened_deck_word R.geometry.atlas hd g).choose
  placed g := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,(opened_deck_word R.geometry.atlas hd g).choose_spec z⟩

end WP.V5.Brownian.BC.OpeningHead
