import Papers.WP.Proof.Local.Complement.TupleExclusion

/-! Actual filled interiors are open regions of the literal full cut
complement. This is proved from actual boundaries and disjoint interiors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FilledComponent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.WordClusters
open WP.V5.Local.ClusterHulls WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.CutSimplicity WP.V5.Local.SupportCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

def filledInterior (s : SupportCluster B hc h W D) : Set B.surface.Point :=
  (clusterSupport B hc h W D P s.val s.property).piece.point ''
    intrinsicInterior (clusterSupport B hc h W D P s.val s.property).piece.model

def liftedInterior (s : SupportCluster B hc h W D) : Set ℍ :=
  B.surface.project ⁻¹' filledInterior B hc h W D P s

theorem filledInterior_open (s : SupportCluster B hc h W D) : IsOpen (filledInterior B hc h W D P s) :=
  (clusterSupport B hc h W D P s.val s.property).piece.image_open

theorem liftedInterior_open (s : SupportCluster B hc h W D) : IsOpen (liftedInterior B hc h W D P s) :=
  (filledInterior_open B hc h W D P s).preimage (source_projection_continuous B.surface hc)

theorem filledInterior_disjoint_boundary_slot (s : SupportCluster B hc h W D)
    (t : SupportSlot B hc h W D P) :
    Disjoint (filledInterior B hc h W D P s) (B.curves.trace (supportSlotCurve B hc h W D P t)) := by
  obtain ⟨d,j⟩ := t
  have hb := boundary_trace_subset_frontier B (clusterSupport B hc h W D P d.val d.property).piece
    (clusterSupport B hc h W D P d.val d.property).region j
  by_cases hsd : s = d
  · cases hsd
    exact (disjoint_frontier_iff_isOpen.mpr (filledInterior_open B hc h W D P s)).symm.mono_right hb
  · exact (Disjoint.frontier_right (filledInterior_open B hc h W D P s)
      (cluster_support_interiors_disjoint B hc h W D P s.val d.val s.property d.property
        (fun he => hsd (Subtype.ext he)))).mono_right hb

theorem filledInterior_disjoint_cut_class (s : SupportCluster B hc h W D)
    (g : B.curves.Primitive) (hg : g ∈ fullCutClasses B hc h W D P) :
    Disjoint (filledInterior B hc h W D P s) (B.curves.trace g) := by
  rcases Finset.mem_union.mp hg with hb | ha
  · obtain ⟨t,_,he⟩ := Finset.mem_image.mp hb
    rw [← he]
    exact filledInterior_disjoint_boundary_slot B hc h W D P s t
  · exact (annular_avoids_support B hc h W D P g ha s).symm

theorem liftedInterior_subset_cutOpen (s : SupportCluster B hc h W D) :
    liftedInterior B hc h W D P s ⊆ cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := by
  intro z hz hcut
  rw [fullCut_eq_source_union B hc h W D P] at hcut
  obtain ⟨p,hp,he⟩ := hcut
  have he' : p = B.surface.project z :=
    (sourceRead B.surface hc h).injective (he.trans (sourceRead_project B.surface hc h z).symm)
  rw [he'] at hp
  obtain ⟨g,hg,hp⟩ := mem_iUnion₂.mp hp
  exact Set.disjoint_left.mp (filledInterior_disjoint_cut_class B hc h W D P s g hg) hz hp

/-- The actual support frontier consists of actual cut boundary curves.
Continuity suffices for the upstairs inclusion; no arbitrary lift dictionary. -/
theorem liftedInterior_frontier_subset_cut (s : SupportCluster B hc h W D) :
    frontier (liftedInterior B hc h W D P s) ⊆
      projection (sourceGroup B.surface h) ⁻¹' downstairsCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := by
  intro z hz
  have hp := (source_projection_continuous B.surface hc).frontier_preimage_subset
    (filledInterior B hc h W D P s) hz
  change B.surface.project z ∈ frontier (filledInterior B hc h W D P s) at hp
  unfold filledInterior at hp
  rw [(clusterSupport B hc h W D P s.val s.property).region.frontier_image] at hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  rw [fullCut_eq_source_union B hc h W D P]
  refine ⟨B.surface.project z,mem_iUnion₂.mpr ⟨supportSlotCurve B hc h W D P ⟨s,j⟩,?_,hj⟩,
    sourceRead_project B.surface hc h z⟩
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨s,j⟩,Finset.mem_univ _,rfl⟩)

end WP.V5.Local.FilledComponent
