import Papers.WP.Proof.Local.BasedCarrier.ClosedWordCatalog
import Papers.WP.Proof.Spectral.Joint.SourceLiftCompatibility
import Papers.WP.Proof.Geometry.CoherentSL.Lift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WordMinimum
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.HyperbolicPacking WP.V5.Stage1

/-- Turn the existing SAME-group lifted positive primitive axis into the
actual isometry-image axis used by native Classes. Physical axis and period
are retained literally. -/
def nativePrimitiveAxis (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (a : PSLAxis Gamma) : PrimitiveAxis (DeckGroup l.group) univ :=
  let := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let := CoherentLift.lift_free (Deck Gamma) l
  let b := WP.V5.Task2.CriticalMoving.Joint.liftAxis Gamma l a
  { deck := deckEquiv l.group b.deck
    axis := b.axis
    isometry := b.isometry
    period := b.period
    period_pos := b.period_pos
    translates t := by rw [deckEquiv_apply];exact b.translates t
    in_domain _ := mem_univ _
    primitive c m hm hcm := by
      apply b.primitive ((deckEquiv l.group).symm c) m hm
      simpa only [map_pow,MulEquiv.symm_apply_apply] using
        congrArg (deckEquiv l.group).symm hcm }

@[simp] theorem nativePrimitiveAxis_axis (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (a : PSLAxis Gamma) : (nativePrimitiveAxis Gamma l a).axis=a.axis := rfl

@[simp] theorem nativePrimitiveAxis_period (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (a : PSLAxis Gamma) : (nativePrimitiveAxis Gamma l a).period=a.period := rfl

end WP.V5.Local.WordMinimum
