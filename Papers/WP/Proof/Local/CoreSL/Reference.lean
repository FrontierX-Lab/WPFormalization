import Papers.WP.Proof.Local.CoreSL.PSLCut
import Papers.WP.Proof.Local.SupportCosets.Orbit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CutTree WP.V5.Local.FilledComponent WP.V5.Local.SupportCut
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface))

/-- The actual original full cut, transported by the complete primitive
class bijection to the SAME coherent ambient matrices. -/
def fullCutSL : Finset (PrimitiveAxisBridge.Classes.Primitive l.group) :=
  cutClasses B.surface hc B.curves l (fullCutClasses B hc h W D P)

lemma fullCutOpen_eq :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    FiniteCut.cutOpen l.group (fullCutSL B hc h W D P l) =
      cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := by
  exact sl_psl_cutOpen_eq B.surface hc B.curves h l (fullCutClasses B hc h W D P)

/-- The same physical reference lift is the original SL cut component at the
same H2 point. This is equality of actual sets before any native model. -/
lemma reference_component_eq (s : SupportCluster B hc h W D) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    FiniteCut.cutComponent l.group (fullCutSL B hc h W D P l) (referencePoint B hc h W D P s) =
      referenceLift B hc h W D P s := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  have hCut := liftedInterior_subset_cutOpen B hc h W D P s (referencePoint_mem B hc h W D P s)
  rw [FiniteCut.cutComponent,fullCutOpen_eq]
  rw [←reference_region_eq_filled_component B hc h W D P s hCut]
  exact (CutTree.componentRegion_eq_componentIn _ _ _ ⟨_,hCut⟩ rfl).symm

lemma reference_domain_eq (s : SupportCluster B hc h W D) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    FiniteCut.pieceDomain l.group (fullCutSL B hc h W D P l) (referencePoint B hc h W D P s) =
      closure (referenceLift B hc h W D P s) := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  exact congrArg closure (reference_component_eq B hc h W D P l s)

end WP.V5.Local.CoreSL
