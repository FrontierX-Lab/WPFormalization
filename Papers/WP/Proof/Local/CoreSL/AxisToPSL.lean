import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Local.Joint.PrimitiveAxes

/-! Native primitive-axis transport for the actual coherent lift. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))

variable [IsCancelSMul l.group ℍ]

def axisDeckEquiv : DeckGroup l.group ≃* Deck Gamma :=
  (deckEquiv l.group).symm.trans l.equivalence

def axisToPSL (r : PrimitiveAxis (DeckGroup l.group) univ) : PSLAxis Gamma where
  deck := axisDeckEquiv Gamma l r.deck
  axis := r.axis
  isometry := r.isometry
  period := r.period
  period_pos := r.period_pos
  translates t := by
    change (l.equivalence ((deckEquiv l.group).symm r.deck) : PSL2) • r.axis t = _
    rw [lift_action]
    change (deckEquiv l.group ((deckEquiv l.group).symm r.deck)).val (r.axis t) = _
    rw [MulEquiv.apply_symm_apply]
    exact r.translates t
  primitive b m hm hb := by
    apply r.primitive ((axisDeckEquiv Gamma l).symm b) m hm
    apply (axisDeckEquiv Gamma l).injective
    simpa only [map_pow,MulEquiv.apply_symm_apply] using hb

end WP.V5.Local.CoreSL
