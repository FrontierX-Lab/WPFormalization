import Papers.WP.Proof.Local.CoreSL.Stabilizer
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Local.CutNielsen.Area

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.NativeQuotient WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

lemma source_cofinite (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (h : DeckRegularity S) (l : SL2Lift (sourceDeck S)) : IsCofinite (sourceGroup S h) := by
  let := source_lift_discrete S l
  let := source_lift_free S l
  have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving (sourceGroup S h) l
  have he : area (sourceGroup S h) univ = WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ := by
    rw [←hMP.map_eq,Measure.map_apply hMP.measurable MeasurableSet.univ,preimage_univ]
  rw [IsCofinite,he]
  exact ⟨source_lift_area_ne_zero S hc l,source_lift_finite_area S hc l⟩

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface))

/-- The original SL cut core domain is the same actual Href Nielsen hull.
All formerly independent native metric/transversal/area specifications are
DERIVED from the SAME given ambient and inherited subgroup lifts. -/
lemma reference_core_eq (s : SupportCluster B hc h W D) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    WP.Geometry.HyperbolicModel.FiniteCut.pieceDomain l.group (fullCutSL B hc h W D P l)
      (referencePoint B hc h W D P s) =
        CoreCover.coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  rw [reference_domain_eq B hc h W D P l s]
  exact (CutNielsen.reference_core_domain B hc h W D P
    (quotientGeometrySpecification_of_lift (sourceGroup B.surface h) l)
    (source_cofinite B.surface hc h l) s
    (quotientGeometrySpecification_of_lift _ (referenceLiftSL B hc h W D P l s))).symm

end WP.V5.Local.CoreSL
