import Papers.WP.Proof.Local.CoreSL.Reference
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut
import Papers.WP.Proof.Local.CutSimplicity.FullCut

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.CutSimplicity
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.PrimitiveTransport WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface))

lemma fullCutSL_simple :
    let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D P l,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) := by
  apply mappedFiniteCut_simple
  intro gamma hgamma
  have hs := fullCutClass_simple B hc h W D P (fullCutIndex B hc h W D P gamma hgamma)
  rw [fullCutClass_index] at hs
  exact hs

lemma fullCutSL_disjoint :
    let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D P l, ∀ d ∈ fullCutSL B hc h W D P l, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  exact mappedFiniteCut_disjoint B.surface hc B.curves l (fullCutClasses B hc h W D P)
    (fun c hcF d hdF hne => fullCutClasses_disjoint B hc h W D P c d hcF hdF hne)

lemma fullCutSL_card : (fullCutSL B hc h W D P l).card=(fullCutClasses B hc h W D P).card :=
  Finset.card_map _

end WP.V5.Local.CoreSL
