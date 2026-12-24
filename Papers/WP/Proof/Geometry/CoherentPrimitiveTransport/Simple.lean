import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic
import Papers.WP.Proof.External.ShortFillingGeometry

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PrimitiveTransport
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- The complete source-to-SL class bijection preserves exact injectivity
of the original representative on its FULL physical half-open period. -/
theorem primitiveEquiv_simple_iff (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (γ : C.Primitive) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    Set.InjOn (S.project ∘ (C.representative γ).axis) (Ico 0 (C.length γ)) ↔
      Set.InjOn (OrbitSurface.projection l.group ∘
        (Classes.representative l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ)).axis)
        (Ico 0 (Classes.length l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ))) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
  let a := WP.V5.Stage1.CoherentLift.axisToSL S l (C.representative γ)
  let c := WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ
  let b := Classes.representative l.group c
  have hab : conjugateOrInverse a.deck b.deck := by
    apply (Classes.class_eq_iff l.group a b).mp
    exact (Classes.class_representative l.group c).symm
  have hraw : Set.InjOn (S.project ∘ (C.representative γ).axis) (Ico 0 (C.length γ)) ↔
      Set.InjOn (OrbitSurface.projection l.group ∘ a.axis) (Ico 0 a.period) := by
    constructor
    · intro h s hs t ht he
      apply h hs ht
      exact congrArg (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l) he
    · intro h s hs t ht he
      apply h hs ht
      apply (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l).injective
      exact he
  exact hraw.trans (rawAxis_injOn_iff_of_relation l.group a b hab)

theorem primitiveEquiv_simpleTrace_iff (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (γ : B.curves.Primitive) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free B.surface l
    SimpleTrace B γ ↔ Set.InjOn (OrbitSurface.projection l.group ∘
      (Classes.representative l.group
        (WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l γ)).axis)
      (Ico 0 (Classes.length l.group
        (WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l γ))) :=
  primitiveEquiv_simple_iff B.surface hc B.curves l γ

end WP.V5.Stage1.PrimitiveTransport
