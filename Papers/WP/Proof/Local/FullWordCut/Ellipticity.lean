import Papers.WP.Proof.Local.FullWordCut.WordAxes
import Papers.WP.Proof.Local.ParabolicCut.Nonaxial

/-! All word types on the literal complete cutting family. The open
cross-support pairwise-disjointness obligation is displayed explicitly as
IsSimpleCut when the ordinary dual-tree/wall-side theorem is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FullWordCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCut WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem fullCut_eq_source_union :
    downstairsCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P) =
      sourceRead B.surface hc h '' (⋃ γ ∈ fullCutClasses B hc h W D P, B.curves.trace γ) := by
  change (⋃ i, pslAxisTrace (sourceGroup B.surface h)
    (sourceCurveAxis B.surface B.curves h (fullCutClass B hc h W D P i))) = _
  simp_rw [← sourceRead_trace B.surface hc h B.curves]
  rw [← Set.image_iUnion]
  apply congrArg (fun s : Set B.surface.Point => sourceRead B.surface hc h '' s)
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨_, fullCutClass_mem B hc h W D P i, hi⟩
  · intro hx
    obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion.mpr ⟨fullCutIndex B hc h W D P γ hγ, ?_⟩
    rwa [fullCutClass_index]

theorem nonannular_word_avoids_full_cut (w : axialWords W)
    (hw : Nonannular B hc h W D (wordCluster B hc h W D w)) :
    Disjoint (projection (sourceGroup B.surface h) '' axisSet w.val)
      (downstairsCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) := by
  rw [← sourceRead_wordTrace B.surface hc h w.val, fullCut_eq_source_union]
  apply (Set.disjoint_image_iff (sourceRead B.surface hc h).injective).2
  rw [Set.disjoint_iUnion_right]
  intro γ
  rw [Set.disjoint_iUnion_right]
  intro hγ
  rcases Finset.mem_union.mp hγ with hb | ha
  · obtain ⟨⟨c, j⟩, _, ht⟩ := Finset.mem_image.mp hb
    have hs : B.curves.trace γ ⊆ frontier
        ((clusterSupport B hc h W D P c.val c.property).piece.point ''
          intrinsicInterior (clusterSupport B hc h W D P c.val c.property).piece.model) := by
      rw [(clusterSupport B hc h W D P c.val c.property).region.frontier_image]
      intro x hx
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rwa [← ht] at hx
    exact (wordTrace_avoids_all_support_frontiers B hc h W D P c.val c.property w hw).mono_right hs
  · exact nonannular_word_avoids_annular B hc h W D P w hw γ ha

/-- Full axial-word ellipticity. The displayed IsSimpleCut premise is still
a specific unproved geometric obligation; this partial bridge does not
license treating the complete supporting-carrier theorem as finished. -/
theorem every_axial_word_fixes_full_component
    (hs : IsSimpleCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) (w : axialWords W) :
    ∃ c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P),
      componentAction (sourceGroup B.surface h) (fullCutAxes B hc h W D P) (axialWordDeck D w) c = c := by
  have hAx := (Finset.mem_filter.mp w.property).2
  rcases cluster_dichotomy B hc h W D (wordCluster B hc h W D w) with hn | ha
  · exact axis_avoids_cut_elliptic _ _ (axialWordDeck D w) hAx
      (nonannular_word_avoids_full_cut B hc h W D P w hn)
  · obtain ⟨L, hL⟩ := annular_word_is_lifted_wall B hc h W D P w ha
    exact axis_is_lifted_wall_elliptic _ _ hs (axialWordDeck D w) hAx L hL

theorem every_word_fixes_full_component
    (hs : IsSimpleCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (g : Deck (sourceGroup B.surface h)) (hg : (g : PSL2) ∈ W) :
    ∃ c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P),
      componentAction (sourceGroup B.surface h) (fullCutAxes B hc h W D P) g c = c := by
  by_cases hne : g = 1
  · obtain ⟨hTree, _, _, _, _⟩ := Classical.dual_cut_tree _ _ hs
    obtain ⟨c⟩ := hTree.connected.nonempty
    refine ⟨c, ?_⟩
    rw [hne, map_one]
    rfl
  · by_cases hAx : IsAxial (g : PSL2)
    · let w : axialWords W := ⟨g.val, Finset.mem_filter.mpr ⟨hg, hAx⟩⟩
      have he : axialWordDeck D w = g := Subtype.ext rfl
      simpa only [he] using every_axial_word_fixes_full_component B hc h W D P hs w
    · exact ParabolicCut.nonaxial_fixes_component _ _ g hne hAx

end WP.V5.Local.FullWordCut
