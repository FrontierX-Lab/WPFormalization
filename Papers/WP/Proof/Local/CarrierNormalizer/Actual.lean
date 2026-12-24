import Papers.WP.Proof.Local.CarrierNormalizer.InteriorAxis
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Local.CyclicCosets.Tuple

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Stage1.CarrierNormalizer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FullWordCut WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.V5.Local.PhysicalCosets WP.V5.Local.CyclicCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Every actual nonannular supporting cluster has a self-normalizing
reference stabilizer. The carrier group, rather than the possibly cyclic
based-tuple subgroup, is normalized. Quotient geometry is constructed
from the given ordinary coherent SL lift inside the proof. -/
theorem actual_reference_stabilizer_self_normalizing
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (P : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) :
    Subgroup.normalizer (referenceStabilizer B hc h W D P s) =
      referenceStabilizer B hc h W D P s := by
  obtain ⟨w,hInside⟩ := support_cluster_has_interior_word B hc h W D P s
  let r := (D w).root
  have hAxis (t : ℝ) : r.axis t ∈ liftedInterior B hc h W D P s := by
    apply hInside
    change B.surface.project (r.axis t) ∈ B.curves.trace
      (B.curves.classOf (axisToSource B.surface hc h r))
    have ht := B.curves.trace_class (axisToSource B.surface hc h r)
    change B.curves.trace (B.curves.classOf (axisToSource B.surface hc h r)) =
      B.surface.project '' range r.axis at ht
    rw [ht]
    exact ⟨r.axis t,mem_range_self t,rfl⟩
  obtain ⟨c,hcAxis⟩ := continuous_axis_in_component (sourceGroup B.surface h)
    (fullCutAxes B hc h W D P) r.axis r.isometry.continuous
    (fun t => liftedInterior_subset_cutOpen B hc h W D P s (hAxis t))
  have hr := axial_in_component_fixes (sourceGroup B.surface h) (fullCutAxes B hc h W D P)
    r.deck r.axis r.period r.translates c hcAxis
  have hAvoid (i) : Disjoint (filledInterior B hc h W D P s)
      (B.curves.trace (fullCutClass B hc h W D P i)) :=
    filledInterior_disjoint_cut_class B hc h W D P s _ (fullCutClass_mem B hc h W D P i)
  have hNorm := component_normalizer_eq_of_interior_axis B hc h (fullCutClass B hc h W D P)
    (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P)
    (filledInterior B hc h W D P s) hAvoid r hInside c hr
  obtain ⟨g,hg⟩ := support_component_stabilizer_conjugate B hc h W D P
    (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift (sourceGroup B.surface h) l)
    s c ⟨r.axis 0,hcAxis 0,hAxis 0⟩
  apply normalizer_self_of_equiv_image _ (MulAut.conj g)
  rwa [←hg]

/-- The same conclusion for EVERY actual lift component, not only its
fixed reference representative. The component/reference conjugacy is
constructed from the actual filled interior. -/
theorem actual_lifted_stabilizer_self_normalizing
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (P : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) (z : ℍ)
    (hz : z ∈ liftedInterior B hc h W D P s) :
    Subgroup.normalizer (liftedSupportStabilizer B hc h W D P s z) =
      liftedSupportStabilizer B hc h W D P s z := by
  have hzCut := liftedInterior_subset_cutOpen B hc h W D P s hz
  let c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P) :=
    ConnectedComponents.mk ⟨z,hzCut⟩
  have hzR : z ∈ componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c :=
    ⟨hzCut,rfl⟩
  have hRsub := component_meeting_support_subset B hc h W D P c s ⟨z,hzR,hz⟩
  have he : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
      connectedComponentIn (liftedInterior B hc h W D P s) z := by
    apply Subset.antisymm
    · exact (componentRegion_preconnected _ _ c).subset_connectedComponentIn hzR hRsub
    · have hsub := connectedComponentIn_mono z (liftedInterior_subset_cutOpen B hc h W D P s)
      rw [← CutTree.componentRegion_eq_componentIn _ _ c ⟨z, hzCut⟩ rfl] at hsub
      exact hsub
  obtain ⟨g,hg⟩ := support_component_stabilizer_conjugate B hc h W D P
    (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift (sourceGroup B.surface h) l)
    s c ⟨z,hzR,hz⟩
  rw [←componentStabilizer_eq_liftedSupportStabilizer B hc h W D P c s z he,hg]
  rw [←Subgroup.map_equiv_normalizer_eq]
  rw [actual_reference_stabilizer_self_normalizing B hc h W D P l s]

end WP.V5.Stage1.CarrierNormalizer
