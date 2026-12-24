import Papers.WP.Proof.Local.SupportCosets.Reference

/-! The fixed source map and the fixed actual quotient topology are used.
The additional input is the existing ordinary quotient metric specification,
not an orbit/carrier/statistical assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.SupportCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.FilledComponent WP.V5.Local.CutTree WP.V5.Local.SupportCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

/-- The SAME already fixed source/quotient point equivalence is continuous
for the actual quotient topology specified by the existing ordinary geometry. -/
theorem continuous_sourceRead
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h)) :
    Continuous (sourceRead B.surface hc h) := by
  rcases QH with ⟨hsy,htr,hsep,htop,hD,hi,hs,ha⟩
  let geom : QuotientGeometrySpecification (sourceGroup B.surface h) := ⟨hsy,htr,hsep,htop,hD,hi,hs,ha⟩
  let _ := metricSpaceFromSpecification (sourceGroup B.surface h) geom
  exact (sourceIsometry B.surface hc h geom).continuous

theorem sourceRead_filled_mem_complement (s : SupportCluster B hc h W D)
    (p : filledInterior B hc h W D P s) :
    sourceRead B.surface hc h p.val ∈ (downstairsCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P))ᶜ := by
  obtain ⟨z,_,he⟩ := B.surface.surjective_on_domain p.val
  have hzU : z ∈ liftedInterior B hc h W D P s := by
    change B.surface.project z ∈ filledInterior B hc h W D P s
    rw [he]
    exact p.property
  have hzC := liftedInterior_subset_cutOpen B hc h W D P s hzU
  change sourceRead B.surface hc h p.val ∉ _
  rw [← he,sourceRead_project]
  exact hzC

/-- The actual map is fixed; its subtype membership proof is an explicit
helper parameter, discharged by the preceding proven geometric theorem. -/
def filledDownstairs (s : SupportCluster B hc h W D)
    (hCut : ∀ p : filledInterior B hc h W D P s,
      sourceRead B.surface hc h p.val ∈ (downstairsCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P))ᶜ) :
    filledInterior B hc h W D P s → DownstairsPoint (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := fun p =>
  ⟨sourceRead B.surface hc h p.val,hCut p⟩

theorem continuous_filledDownstairs
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D) : Continuous (filledDownstairs B hc h W D P s (sourceRead_filled_mem_complement B hc h W D P s)) :=
  ((continuous_sourceRead B hc h QH).comp continuous_subtype_val).subtype_mk _

theorem filledDownstairs_same_component
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D) (p q : filledInterior B hc h W D P s) :
    ConnectedComponents.mk (filledDownstairs B hc h W D P s (sourceRead_filled_mem_complement B hc h W D P s) p) =
      ConnectedComponents.mk (filledDownstairs B hc h W D P s (sourceRead_filled_mem_complement B hc h W D P s) q) := by
  let _ : PreconnectedSpace (filledInterior B hc h W D P s) :=
    isPreconnected_iff_preconnectedSpace.mp (clusterSupport B hc h W D P s.val s.property).piece.image_connected
  exact ConnectedComponents.coe_eq_coe'.mpr
    ((isPreconnected_range (continuous_filledDownstairs B hc h W D P QH s)).subset_connectedComponent
      (mem_range_self q) (mem_range_self p))

theorem downstairs_component_at_meeting
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D) (z : ℍ)
    (hzR : z ∈ componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
    (hzU : z ∈ liftedInterior B hc h W D P s) :
    downstairsComponent (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
      ConnectedComponents.mk (filledDownstairs B hc h W D P s (sourceRead_filled_mem_complement B hc h W D P s) ⟨B.surface.project z,hzU⟩) := by
  rw [← hzR.2]
  change ConnectedComponents.mk (projectCutPoint _ _ ⟨z,hzR.1⟩) = _
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext (sourceRead_project B.surface hc h z).symm

/-- All actual cut components meeting this ONE actual filled interior lie
over the same actual downstairs component. No orbit equality is assumed. -/
theorem downstairs_components_eq_of_support_meet
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (c d : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (hcmeet : (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ∩
      liftedInterior B hc h W D P s).Nonempty)
    (hdmeet : (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) d ∩
      liftedInterior B hc h W D P s).Nonempty) :
    downstairsComponent (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
      downstairsComponent (sourceGroup B.surface h) (fullCutAxes B hc h W D P) d := by
  obtain ⟨z,hzR,hzU⟩ := hcmeet
  obtain ⟨w,hwR,hwU⟩ := hdmeet
  rw [downstairs_component_at_meeting B hc h W D P c s z hzR hzU,
    downstairs_component_at_meeting B hc h W D P d s w hwR hwU]
  exact filledDownstairs_same_component B hc h W D P QH s _ _

end WP.V5.Local.SupportCosets
