import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut
import Papers.WP.Proof.Topology.ActualFiniteCutAmbientPrimitiveProjection

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicTransport
open Set
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- The original physical curve parametrizations agree on ALL real parameters
up to their genuine conjugacy/inverse phase and orientation. -/
theorem primitiveEquiv_inverse_axis_map (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (c : Classes.Primitive l.group) :
    let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    ∃ phase : ℝ, ∃ reverse : Bool, ∀ t : ℝ,
      WP.V5.Stage1.CoherentLift.sourceIsometry S hc l
        (OrbitSurface.projection l.group ((Classes.representative l.group c).axis t)) =
      S.project ((C.representative
        ((WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l).symm c)).axis
          (if reverse then phase - t else phase + t)) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  let e := WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l
  let a := Classes.representative l.group c
  let b := WP.V5.Stage1.CoherentLift.axisToSL S l (C.representative (e.symm c))
  have hab : conjugateOrInverse a.deck b.deck := by
    apply (Classes.class_eq_iff l.group a b).mp
    exact (Classes.class_representative l.group c).trans (e.apply_symm_apply c).symm
  obtain ⟨p, r, h⟩ := FiniteCut.IntrinsicBoundary.projectedAxes_parameter_map l.group a b hab
  refine ⟨p, r, fun t => ?_⟩
  exact congrArg (WP.V5.Stage1.CoherentLift.sourceIsometry S hc l) (h t)

theorem primitiveEquiv_inverse_trace (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (c : Classes.Primitive l.group) :
    let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    WP.V5.Stage1.CoherentLift.sourceIsometry S hc l '' Classes.trace l.group c =
      C.trace ((WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l).symm c) := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_discrete S l
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  have h := WP.V5.Stage1.CoherentLift.primitiveEquiv_trace S hc C l
    ((WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l).symm c)
  simpa only [Equiv.apply_symm_apply] using h

theorem primitiveEquiv_inverse_length (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (c : Classes.Primitive l.group) :
    let := WP.V5.Stage1.CoherentLift.source_lift_free S l
    C.length ((WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l).symm c) =
      Classes.length l.group c := by
  dsimp only
  let := WP.V5.Stage1.CoherentLift.source_lift_free S l
  have h := WP.V5.Stage1.CoherentLift.primitiveEquiv_length S hc C l
    ((WP.V5.Stage1.CoherentLift.primitiveEquiv S hc C l).symm c)
  simpa only [Equiv.apply_symm_apply] using h.symm

theorem affine_phase_compose (p q : ℝ) (r s : Bool) :
    ∃ phase : ℝ, ∃ reverse : Bool, ∀ t : ℝ,
      (if s then q - (if r then p - t else p + t)
        else q + (if r then p - t else p + t)) =
      (if reverse then phase - t else phase + t) := by
  cases r <;> cases s
  · exact ⟨q + p, false, fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; ring⟩
  · exact ⟨q - p, true, fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; ring⟩
  · exact ⟨q + p, true, fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; ring⟩
  · exact ⟨q - p, false, fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; ring⟩

end WP.V5.Stage1.IntrinsicTransport
