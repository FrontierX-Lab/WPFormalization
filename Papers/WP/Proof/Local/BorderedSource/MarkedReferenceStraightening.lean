import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! Straighten the same reference word on the actual bordered marked
image. The chosen quotient homeomorphism is induced by its actual
equivariant plane marking. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Topology.SimpleLoopPrimitive (mapLoop)

/-- The chosen original closed loop has an actual simple primitive axis
on the given marked cap, with the same deck word. The geodesic is in the
exact oriented free homotopy class of the literal marked image loop. -/
theorem actual_marked_axis_of_original_reference_loop
    {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val k} {L : Fin k → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (l' : SL2Lift (Deck (BorderedWP.markedImage ρ))) [DiscreteTopology l'.group] [IsCancelSMul l'.group ℍ]
    (a : PSLAxis R.val) (f : ClosedLoop (OrbitSurface R.val)) (hs : f.Simple)
    (F : C(unitInterval,ℍ)) (hF : projection R.val ∘ F = f.map)
    (hEnd : F 1 = (a.deck : PSL2) • F 0) :
    let Γ := BorderedWP.markedImage ρ
    let e := markedReferenceDeckEquiv ρ
    ∃ (W : ℍ ≃ₜ ℍ) (hW : ∀ (d : Deck R.val) (z : ℍ), W (d • z) = e d • W z)
      (b : PSLAxis Γ) (g : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface l'.group)),
      b.deck = e a.deck ∧ g.Simple ∧
      InjOn (projection Γ ∘ b.axis) (Ico 0 b.period) ∧
      (∀ t, liftHomeomorph Γ l' (g.map t) = projection Γ (b.axis ((t:ℝ)*b.period))) ∧
      (mapLoop ⟨(markedOrbitHomeomorph e W hW).trans (liftHomeomorph Γ l').symm,
        ((markedOrbitHomeomorph e W hW).trans (liftHomeomorph Γ l').symm).continuous⟩ f).FreelyHomotopic g := by
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let e := markedReferenceDeckEquiv ρ
  obtain ⟨W,_,hW₀⟩ := ρ.property.marking
  have hW (d : Deck R.val) (z : ℍ) : W (d • z) = e d • W z := hW₀ d z
  let E := (markedOrbitHomeomorph e W hW).trans (liftHomeomorph Γ l').symm
  let q := mapLoop (⟨E,E.continuous⟩ : C(OrbitSurface R.val,WP.Geometry.HyperbolicModel.OrbitSurface l'.group)) f
  have hSimple : q.Simple := by
    intro t ht u hu he
    exact hs ht hu (E.injective he)
  let G : C(unitInterval,ℍ) := ⟨W ∘ F,W.continuous.comp F.continuous⟩
  let γ := l'.equivalence.symm (e a.deck)
  have hG : WP.Geometry.HyperbolicModel.OrbitSurface.projection l'.group ∘ G = q.map := by
    funext t
    apply (liftHomeomorph Γ l').injective
    have he : projection R.val (F t) = f.map t := congrFun hF t
    change projection Γ (W (F t)) =
      liftHomeomorph Γ l' ((liftHomeomorph Γ l').symm (markedOrbitHomeomorph e W hW (f.map t)))
    rw [Homeomorph.apply_symm_apply,←he]
    rfl
  have hGEnd : G 1 = (γ : SL(2,ℝ)) • G 0 := by
    change W (F 1) = (γ : SL(2,ℝ)) • W (F 0)
    rw [hEnd]
    change W (a.deck • F 0) = _
    rw [hW,←lift_action Γ l']
    rw [show l'.equivalence γ = e a.deck from MulEquiv.apply_symm_apply _ _]
    rfl
  have hAx : IsAxial (l'.equivalence γ : PSL2) := by
    rw [show l'.equivalence γ = e a.deck from MulEquiv.apply_symm_apply _ _]
    exact marked_reference_axis_is_axial ρ l a
  have ha : 2 < |Matrix.trace (γ : SL(2,ℝ)).val| :=
    (isAxial_mk_iff _).mp ((l'.projects γ).symm ▸ hAx)
  have hp := primitive_of_simple_hyperbolic_lift l'.group q hSimple G (congrFun hG) γ hGEnd ha
  let p := primitiveAxis l'.group γ ha hp
  let b : PSLAxis Γ := {
    deck := l'.equivalence γ
    axis := p.axis
    isometry := p.isometry
    period := p.period
    period_pos := p.period_pos
    translates := fun t => (lift_action Γ l' γ _).trans (p.translates t)
    primitive := fun d n hn he => hp (l'.equivalence.symm d) n hn (by
      apply l'.equivalence.injective
      simpa only [map_pow,MulEquiv.apply_symm_apply] using he) }
  let g := primitiveLoop l'.group p
  refine ⟨W,hW,b,g,MulEquiv.apply_symm_apply _ _,?_,?_,fun _ => rfl,?_⟩
  · exact primitiveLoop_simple_of_simple_lift l'.group q hSimple G (congrFun hG) γ hGEnd ha hp
  · intro t ht u hu he
    exact simple_hyperbolicAxis_injOn l'.group q hSimple G (congrFun hG) γ hGEnd ha
      ht hu ((liftHomeomorph Γ l').injective he)
  · exact freelyHomotopic_primitiveLoop_of_lift l'.group q G hG γ hGEnd ha hp

end WP.V5.Local.BorderedSource
