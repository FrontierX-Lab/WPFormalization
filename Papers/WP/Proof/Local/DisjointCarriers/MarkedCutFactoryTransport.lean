import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeCore
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! Literal transport from a chamber base point to the original cut
factory's representative. The same original deck element moves the open
chamber, the closed core and its effective return group. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.ActualCutFibre WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory

/-- Replace a chamber base point by its selected factory representative
using the original deck transporter, retaining the same coordinate for
the closed domain and effective cut group. -/
theorem original_factory_domain_and_group
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (K : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ cutOpen l.group K) :
    let v := factoryVertex l.group K z hz
    let w := GlobalFactory.lift l.group K v
    let d := factoryTransporter l.group K z hz
    let Q : PSL2 := l.equivalence d
    (fun p : ℍ => Q • p) '' pieceDomain l.group K z = pieceDomain l.group K w ∧
    (Deck (cutSurface Γ l K z)).map (MulAut.conj Q).toMonoidHom =
      Deck (cutSurface Γ l K w) := by
  intro v w d Q
  have h := factoryTransporter_spec l.group K z hz
  have hAction (p : ℍ) : Q • p = d • p := lift_action (Deck Γ) l d p
  constructor
  · have hD := (Homeomorph.smul d).image_closure (cutComponent l.group K z)
    change (fun p : ℍ => d • p) '' pieceDomain l.group K z =
      closure ((fun p : ℍ => d • p) '' cutComponent l.group K z) at hD
    exact (image_congr fun p _ => hAction p).trans (hD.trans (congrArg closure h))
  · have hD := actual_cutSurface_translated_group Γ l K z hz d
    have hC := (FiniteCut.image_cutComponent l.group K d z hz).symm.trans h
    refine hD.trans ?_
    unfold Deck cutSurface cutStabilizer pieceStabilizer
    rw [hC]

end WP.V5.Stage1.DisjointCarriers
