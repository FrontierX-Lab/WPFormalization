import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Local.CoreEndsDictionary.JointType
import Papers.WP.Proof.Local.CoreSL.FullCutSpecs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.CuspLabels
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut WP.V5.Local.SupportCut
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.Local.CoreMarking WP.V5.Local.FilledComponent
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

/-- The COMPLETE boundary-label dictionary uses the inherited native SL
classes, their original physical periods and full quotient traces. The native
local-geodesic-boundary hypothesis is discharged by the actual cut factory. -/
theorem reference_boundary_labels
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D) {k : ℕ}
    (bd : BoundarySystem (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) k) :
    let Gamma := subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)
    let lH := referenceLiftSL B hc h W D SP l s
    let := lift_discrete (Deck Gamma) lH
    let := native_free_of_torsionFree (Deck Gamma) Gamma.property.2
    let := lift_free (Deck Gamma) lH
    ∃ e : Fin k ≃ BoundaryPrimitiveClass lH.group (CoreCover.coreDomain Gamma.val.group),
      ∀ i, Classes.length lH.group (e i).val=bd.lengths i ∧
        quotientHomeomorph Gamma lH '' Classes.trace lH.group (e i).val=pslAxisTrace Gamma (bd.axis i) ∧
        componentEquiv (coreBoundaryHomeomorph Gamma lH)
          (boundaryClassComponent lH.group (CoreCover.coreDomain Gamma.val.group)
            (core_invariant_sl Gamma lH) (CoreCover.coreDomain_closed Gamma.val.group) (e i))=bd.componentIndex i := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let Gamma := subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)
  let lH := referenceLiftSL B hc h W D SP l s
  let := lift_discrete (Deck Gamma) lH
  let := native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := lift_free (Deck Gamma) lH
  have hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l) := by
    rw [fullCutOpen_eq]
    exact liftedInterior_subset_cutOpen B hc h W D SP s (referencePoint_mem B hc h W D SP s)
  have hgeo := FiniteCut.pieceDomain_locallyGeodesicBoundary l.group (fullCutSL B hc h W D SP l)
    (fullCutSL_simple B hc h W D SP l) (fullCutSL_disjoint B hc h W D SP l)
    (referencePoint B hc h W D SP s) hz
  rw [reference_core_eq B hc h W D SP l s] at hgeo
  refine ⟨nativeBoundaryPrimitiveEquiv Gamma lH bd hgeo,fun i => ?_⟩
  exact ⟨nativeBoundaryPrimitive_length Gamma lH bd i,nativeBoundaryPrimitive_trace Gamma lH bd i,
    nativeBoundaryPrimitive_component Gamma lH bd hgeo i⟩

end WP.V5.Local.CoreEndsDictionary
