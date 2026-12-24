import Papers.WP.Proof.Local.CarrierMinimality.Cluster
import Papers.WP.Proof.Local.CarrierWords.SingleSupport

/-! Paper-specific minimality among genuine based geometric competitors.
All interior/boundary word and graph-coverage steps are proved above. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierMinimality
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.WordClusters WP.V5.Local.SupportCut WP.V5.Local.CarrierWords
open WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)

theorem support_minimal_of_actual_word_carrying (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)
    (Z : IntrinsicPiece B) (RG : IntrinsicRegionData B Z) (BD : IntrinsicBoundaryData B Z)
    (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h))
    (hmeet : (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ∩
      B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty)
    (hfix : ∀ w : axialWords W, axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h) (boundaryAxes Z h) c)
    (s : {d : Cluster B hc h W D // Nonannular B hc h W D d}) :
    (clusterSupport B hc h W D P s.val s.property).piece.point ''
      intrinsicInterior (clusterSupport B hc h W D P s.val s.property).piece.model ⊆
        Z.point '' intrinsicInterior Z.model := by
  have hCover : ∀ q ∈ catalog B hc h W D,
      (B.curves.trace q ⊆ Z.point '' intrinsicInterior Z.model) ∨
        ∃ j : Fin Z.model.boundaries, q = Z.primitiveProjection (Z.boundary.curve j) := by
    intro q hq
    obtain ⟨w,hw⟩ := catalog_class_has_word B hc h W D q hq
    rw [← hw]
    exact carried_word_interior_or_boundary B hc h Z RG BD W D c hmeet w (hfix w)
  exact (clusterSupport B hc h W D P s.val s.property).minimal Z RG BD
    (nonannular_cluster_all_interior B hc h W D Z RG BD hCover s.val s.property)

/-- The competitor carries the WHOLE original subgroup in ONE actual lift.
The required word fixation is proved, not an additional interface field. -/
theorem support_minimal_of_based_tuple_carried {j : ℕ} (a : Fin j → PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) (P : SupportingPieceClassics B hc)
    (Z : IntrinsicPiece B) (RG : IntrinsicRegionData B Z) (BD : IntrinsicBoundaryData B Z)
    (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h))
    (hmeet : (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ∩
      B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty)
    (hCarry : tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (boundaryAxes Z h) c).map
      (sourceGroup B.surface h).val.group.subtype)
    (s : {d : Cluster B hc h (shortBasedWords a) D // Nonannular B hc h (shortBasedWords a) D d}) :
    (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.point ''
      intrinsicInterior (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.model ⊆
        Z.point '' intrinsicInterior Z.model := by
  apply support_minimal_of_actual_word_carrying B hc h (shortBasedWords a) D P Z RG BD c hmeet ?_ s
  intro w
  have hm := shortBasedWords_mem_generated a w.val (Finset.mem_filter.mp w.property).1
  obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (hCarry hm)
  have he' : b = axialWordDeck D w := Subtype.ext he
  exact he' ▸ hb

/-- The actual noncyclic tuple has a genuine support contained in EVERY
actual geodesic subsurface carrying it in the geometric based sense. The
ordinary cut/cover dictionary relates this explicit sense to pi1; no separate
free-class carriers or orientation-reversing native lifts are substituted. -/
theorem noncyclic_tuple_minimal_support {j : ℕ} (a : Fin j → PSL2)
    (hGamma : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) (P : SupportingPieceClassics B hc)
    (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃ s : {d : Cluster B hc h (shortBasedWords a) D // Nonannular B hc h (shortBasedWords a) D d},
      ∀ (Z : IntrinsicPiece B) (_RG : IntrinsicRegionData B Z) (_BD : IntrinsicBoundaryData B Z)
        (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h)),
        (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ∩
          B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty →
        tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (boundaryAxes Z h) c).map
          (sourceGroup B.surface h).val.group.subtype →
        (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.point ''
          intrinsicInterior (clusterSupport B hc h (shortBasedWords a) D P s.val s.property).piece.model ⊆
            Z.point '' intrinsicInterior Z.model := by
  obtain ⟨s,hUnique,hCut,hCommon⟩ := noncyclic_tuple_single_support_full_cut B hc h a hGamma D P hn
  refine ⟨s,?_⟩
  intro Z RG BD c hmeet hCarry
  exact support_minimal_of_based_tuple_carried B hc h a D P Z RG BD c hmeet hCarry s

end WP.V5.Local.CarrierMinimality
