import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PrimitiveTransport
open Set
open WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- Actual intersection points, rather than length labels, are carried by
the SAME source isometry and complete primitive-class bijection. -/
theorem primitiveEquiv_trace_inter (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (γ δ : C.Primitive) :
    let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    WP.V5.Stage1.CoherentLift.sourceIsometry S hc l ''
      (Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ) ∩
        Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l δ)) =
      C.trace γ ∩ C.trace δ := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  rw [Set.image_inter (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l).injective,
    WP.V5.Stage1.CoherentLift.primitiveEquiv_trace,
    WP.V5.Stage1.CoherentLift.primitiveEquiv_trace]

theorem primitiveEquiv_disjoint_iff (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (γ δ : C.Primitive) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    Disjoint (Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ))
      (Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l δ)) ↔
      Disjoint (C.trace γ) (C.trace δ) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  rw [← Set.disjoint_image_iff (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l).injective,
    WP.V5.Stage1.CoherentLift.primitiveEquiv_trace,
    WP.V5.Stage1.CoherentLift.primitiveEquiv_trace]

theorem primitiveEquiv_inter_finite_iff (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (γ δ : C.Primitive) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    (Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ) ∩
      Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l δ)).Finite ↔
      (C.trace γ ∩ C.trace δ).Finite := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  rw [← Set.finite_image_iff (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l).injective.injOn,
    primitiveEquiv_trace_inter]

/-- The actual sets of intersection points are equivalent, so the ORIGINAL
geometric intersection cardinal is preserved, including the infinite case. -/
theorem primitiveEquiv_inter_card (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (γ δ : C.Primitive) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    Nat.card ↥(Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ) ∩
      Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l δ)) =
      Nat.card ↥(C.trace γ ∩ C.trace δ) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  let E := WP.V5.Stage1.CoherentLift.sourceIsometry S hc l
  let K := Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l γ) ∩
    Classes.trace l.group (WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l δ)
  exact Nat.card_congr ((Equiv.Set.image E K E.injective).trans
    (Set.equivOfEq (primitiveEquiv_trace_inter S hc C l γ δ)))

end WP.V5.Stage1.PrimitiveTransport
