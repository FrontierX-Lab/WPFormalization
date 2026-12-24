import Papers.WP.Proof.Local.CoreSL.BoundaryFactory
import Papers.WP.Proof.Local.CoreSL.NativeCore
import Papers.WP.Proof.Local.CoreSL.FullCutSpecs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCut
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel WP.V5.Local.CoreMarking

/-- COMPLETE formal boundary circles of the SAME actual word-graph reference
core are constructed, not supplied as a new carrier/source field. The given
lift is inherited on the actual subgroup, including its peripheral signs. -/
theorem exists_reference_boundarySystem
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D) :
    ∃ k : ℕ, Nonempty (BoundarySystem
      (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) k) ∧
        k ≤ 2*(fullCutClasses B hc h W D P).card := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let Gamma := subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)
  let lH := referenceLiftSL B hc h W D P l s
  let := native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := lift_free (Deck Gamma) lH
  have hz := liftedInterior_subset_cutOpen B hc h W D P s (referencePoint_mem B hc h W D P s)
  have hzSL : referencePoint B hc h W D P s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D P l) := by
    rwa [fullCutOpen_eq]
  obtain ⟨k,hbd,hk⟩ := exists_boundarySystem_of_cut Gamma lH l.group
    (fullCutSL B hc h W D P l) (fullCutSL_simple B hc h W D P l)
    (fullCutSL_disjoint B hc h W D P l) (referencePoint B hc h W D P s) hzSL
    (reference_group_eq B hc h W D P l s).symm (reference_core_eq B hc h W D P l s)
  refine ⟨k,hbd,?_⟩
  rwa [fullCutSL_card] at hk

end WP.V5.Local.CoreSL
