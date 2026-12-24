import Papers.WP.Proof.Local.FilledComponent.BasedCarrier

/-! Once the true common filled lift is known, actual short-word axes
cannot select a different nonannular support. Annular words are actual
formal boundary classes of this SAME support, with boundary multiplicity
retained by the native formal slot index. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierWords
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.WordClusters
open WP.V5.Local.ClusterHulls WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.CutSimplicity WP.V5.Local.Complement WP.V5.Local.FilledComponent WP.V5.Local.SupportCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem nonannular_word_uses_same_support
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D)
    (hR : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ⊆ liftedInterior B hc h W D P s)
    (w : axialWords W)
    (hfix : axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
    (hw : Nonannular B hc h W D (wordCluster B hc h W D w)) : wordCluster B hc h W D w = s.val := by
  by_contra hne
  let d := wordCluster B hc h W D w
  let Q := clusterSupport B hc h W D P d hw
  have hdis := cluster_support_interiors_disjoint B hc h W D P s.val d s.property hw
    (fun he => hne he.symm)
  have hRdis : Disjoint (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
      (B.surface.project ⁻¹' (Q.piece.point '' intrinsicInterior Q.piece.model)) := by
    apply Set.disjoint_left.mpr
    intro z hzR hzQ
    exact Set.disjoint_left.mp hdis (hR hzR) hzQ
  have hcldis := hRdis.closure_left (Q.piece.image_open.preimage (source_projection_continuous B.surface hc))
  have hAx := stabilizer_axis_in_closure _ _ (fullCut_isSimple B hc h W D P) c (axialWordDeck D w)
    hfix (Finset.mem_filter.mp w.property).2
  have hz : (D w).root.axis 0 ∈ axisSet w.val := by rw [(D w).axisSet_eq]; exact mem_range_self 0
  have htrace : closedWordTrace B.surface w.val ⊆ Q.piece.point '' intrinsicInterior Q.piece.model := by
    rw [← closedWordClass_trace B.surface hc h B.curves W D w]
    exact Q.contains _ (wordClass_mem_cluster B hc h W D w)
  exact Set.disjoint_left.mp hcldis (hAx hz) (htrace ⟨_,hz,rfl⟩)

/-- Annular words give a literal FORMAL boundary slot of the same intrinsic
piece. The projected primitive class may have two slots; none is collapsed. -/
theorem annular_word_is_same_support_boundary
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D)
    (hR : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ⊆ liftedInterior B hc h W D P s)
    (w : axialWords W)
    (hfix : axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
    (hw : Annular B hc h W D (wordCluster B hc h W D w)) :
    ∃ j : Fin (clusterSupport B hc h W D P s.val s.property).piece.model.boundaries,
      closedWordClass B.surface hc h B.curves W D w =
        (clusterSupport B hc h W D P s.val s.property).piece.primitiveProjection
          ((clusterSupport B hc h W D P s.val s.property).piece.boundary.curve j) := by
  let Q := clusterSupport B hc h W D P s.val s.property
  let g := closedWordClass B.surface hc h B.curves W D w
  have havoid := annular_avoids_support B hc h W D P g (annular_word_mem B hc h W D w hw) s
  have hAx := stabilizer_axis_in_closure _ _ (fullCut_isSimple B hc h W D P) c (axialWordDeck D w)
    hfix (Finset.mem_filter.mp w.property).2
  have hz : (D w).root.axis 0 ∈ axisSet w.val := by rw [(D w).axisSet_eq]; exact mem_range_self 0
  have htrace : B.surface.project ((D w).root.axis 0) ∈ B.curves.trace g := by
    rw [closedWordClass_trace B.surface hc h B.curves W D w]
    exact ⟨_,hz,rfl⟩
  have hcl : B.surface.project ((D w).root.axis 0) ∈ closure (Q.piece.point '' intrinsicInterior Q.piece.model) :=
    (source_projection_continuous B.surface hc).closure_preimage_subset _ (closure_mono hR (hAx hz))
  have hfront : B.surface.project ((D w).root.axis 0) ∈ frontier (Q.piece.point '' intrinsicInterior Q.piece.model) := by
    rw [frontier,Q.piece.image_open.interior_eq]
    exact ⟨hcl,fun hmem => Set.disjoint_left.mp havoid htrace hmem⟩
  rw [Q.region.frontier_image] at hfront
  obtain ⟨j,hj⟩ := mem_iUnion.mp hfront
  refine ⟨j,?_⟩
  by_contra hne
  have hd := boundary_disjoint_foreign B hc Q.piece Q.region g havoid j hne
  exact Set.disjoint_left.mp hd htrace hj

end WP.V5.Local.CarrierWords
