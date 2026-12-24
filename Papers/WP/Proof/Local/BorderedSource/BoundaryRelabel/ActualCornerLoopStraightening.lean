import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCurveGraphPantsPaths
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant
import Papers.WP.Proof.Local.CoreSL.Quotient

/-! Retain the genuine original lifted piece of a simple closed loop
alongside its straightened primitive geodesic on the very same surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops

variable {R : CofiniteSurfaceGroup}

/-- A literal lift of a simple loop with hyperbolic endpoint monodromy
supplies a simple original primitive axis and an exactly matching real
periodic lift retaining the entire original compact lift piece. -/
theorem actual_simple_primitive_axis_with_original_loop_period
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (f : ClosedLoop (OrbitSurface l.group)) (hSimple : f.Simple)
    (F : C(I,ℍ)) (hF : ∀ t, OrbitSurface.projection l.group (F t) = f.map t)
    (d : l.group) (hEnd : F 1 = (d : SL(2, ℝ)) • F 0)
    (hHyp : 2 < |Matrix.trace (d : SL(2, ℝ)).val|) :
    ∃ (a : ActualSimpleOriginalCurve R.val) (G : C(ℝ,ℍ)),
      a.val.deck = l.equivalence d ∧
      (∀ t, G (t+1) = (a.val.deck : PSL2) • G t) ∧
      (∀ t : I, G t.val = F t) := by
  let hPrim := primitive_of_simple_hyperbolic_lift l.group f hSimple F hF d hEnd hHyp
  let b := primitiveAxis l.group d hHyp hPrim
  let a := axisToPSL R.val l b
  have hSimpleB : InjOn (OrbitSurface.projection l.group ∘ b.axis) (Ico 0 b.period) :=
    FreeLoops.injOn_Ico_of_period_congruence _ b.period b.period_pos
      (projected_hyperbolicAxis_congruence l.group f hSimple F hF d hEnd hHyp hPrim)
  have hSimpleA : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period) := by
    intro x hx y hy he
    let e := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
    exact hSimpleB hx hy (e.injective he)
  have hDeck : a.deck = l.equivalence d := by
    change l.equivalence ((deckEquiv l.group).symm (deckEquiv l.group d)) = _
    rw [MulEquiv.symm_apply_apply]
  let G := wholeLift l.group F d hEnd
  refine ⟨⟨a,hSimpleA⟩,G,hDeck,?_,wholeLift_on_unit l.group F d hEnd⟩
  intro t
  change G (t+1) = (a.deck : PSL2) • G t
  rw [hDeck,lift_action]
  exact wholeLift_add_one l.group F d hEnd t

end WP.V5.BoundaryRelabelProposal
