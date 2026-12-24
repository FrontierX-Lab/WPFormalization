import Papers.WP.Proof.Local.PositiveGenusFramePair.Deck
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveLoopMinimum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FramePair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
variable (Gamma : SurfaceGroup) (x : PSL2) (l : SL2Lift (Deck Gamma))
  (m : SL2Lift (Deck (reframedSurface Gamma x)))

def frameMatrixTransport : m.group≃*l.group :=
  m.equivalence.trans ((frameDeckEquiv Gamma x).trans l.equivalence.symm)

theorem frameMatrixTransport_project (g : m.group) :
    (l.equivalence (frameMatrixTransport Gamma x l m g):PSL2)=
      x*(m.equivalence g:PSL2)*x⁻¹ := by
  change (l.equivalence (l.equivalence.symm (frameDeckEquiv Gamma x (m.equivalence g))):PSL2)=_
  rw [MulEquiv.apply_symm_apply,frameDeckEquiv_coe]

variable [IsCancelSMul l.group ℍ] [IsCancelSMul m.group ℍ]

def frameDeckTransport : DeckGroup m.group≃*DeckGroup l.group :=
  (deckEquiv m.group).symm.trans ((frameMatrixTransport Gamma x l m).trans (deckEquiv l.group))

theorem frameDeckTransport_action (g : DeckGroup m.group) (p : ℍ) :
    (frameDeckTransport Gamma x l m g).val (x • p)=x • g.val p := by
  change (deckEquiv l.group (frameMatrixTransport Gamma x l m ((deckEquiv m.group).symm g))).val
    (x • p)=_
  rw [deckEquiv_apply,←lift_action _ l,frameMatrixTransport_project]
  simp only [mul_smul,inv_smul_smul]
  rw [lift_action _ m]
  rw [←deckEquiv_apply m.group ((deckEquiv m.group).symm g),MulEquiv.apply_symm_apply]

/-- The actual original primitive axis, transported by the physical frame.
Every parameter and the original positive physical period are retained. -/
def frameAxis (u : PrimitiveAxis (DeckGroup m.group) univ) :
    PrimitiveAxis (DeckGroup l.group) univ where
  deck:=frameDeckTransport Gamma x l m u.deck
  axis:=fun t=>x • u.axis t
  isometry:=(isometry_smul ℍ x).comp u.isometry
  period:=u.period
  period_pos:=u.period_pos
  translates t:=by rw [frameDeckTransport_action,u.translates]
  in_domain _:=mem_univ _
  primitive:=by
    intro b n hn he
    apply u.primitive ((frameDeckTransport Gamma x l m).symm b) n hn
    apply (frameDeckTransport Gamma x l m).injective
    rw [map_pow,MulEquiv.apply_symm_apply]
    exact he

@[simp] theorem frameAxis_period (u : PrimitiveAxis (DeckGroup m.group) univ) :
    (frameAxis Gamma x l m u).period=u.period:=rfl

/-- Literal simultaneous original deck endpoint, with the SAME two lifts. -/
theorem frameAxis_endpoint (u : PrimitiveAxis (DeckGroup m.group) univ) :
    (l.equivalence ((deckEquiv l.group).symm (frameAxis Gamma x l m u).deck):PSL2)=
      x*(m.equivalence ((deckEquiv m.group).symm u.deck):PSL2)*x⁻¹ := by
  change (l.equivalence ((deckEquiv l.group).symm
    (deckEquiv l.group (frameMatrixTransport Gamma x l m ((deckEquiv m.group).symm u.deck)))):PSL2)=_
  rw [MulEquiv.symm_apply_apply]
  exact frameMatrixTransport_project Gamma x l m _

end WP.V5.Local.FramePair
