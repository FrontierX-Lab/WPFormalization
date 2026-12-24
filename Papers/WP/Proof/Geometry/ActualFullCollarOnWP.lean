import Papers.WP.Proof.Geometry.ActualCollarThreshold
import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Trace
import Papers.WP.Proof.External.CollarGeometry

/-! The original collar geometry is realized on the actual WP primitive
classes with the same normalized quotient and trace bijection. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

universe u v w z

namespace WP.V5.Stage1.CollarLifted

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicThin
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)

include A AC in
/-- Both clauses of the printed short-geodesic collar statement hold for
the actual source primitive and disjointness catalogues. -/
theorem actual_collar_geometry : CollarGeometry G H T := by
  constructor
  · intro g n X γ hShort
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let l := chosenSourceLift B.surface
    let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
    let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
    let e := primitiveEquiv B.surface hc B.curves l
    let β := A.primitiveEquiv g n X γ
    have hLength : Classes.length l.group (e β) = H.length γ :=
      (primitiveEquiv_length B.surface hc B.curves l β).trans (A.length_eq g n X γ)
    apply (AC.simple_iff g n X γ).mpr
    apply (primitiveEquiv_simpleTrace_iff B hc l β).mpr
    exact actual_full_short_primitive_axis_injOn l.group (Classes.representative l.group (e β))
      (hLength.trans_lt hShort)
  · intro g n X γ δ hne _ _ hγ hδ
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let l := chosenSourceLift B.surface
    let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
    let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
    let e := primitiveEquiv B.surface hc B.curves l
    let α := A.primitiveEquiv g n X γ
    let β := A.primitiveEquiv g n X δ
    have hLength (κ : H.Primitive g n X) :
        Classes.length l.group (e (A.primitiveEquiv g n X κ)) = H.length κ :=
      (primitiveEquiv_length B.surface hc B.curves l (A.primitiveEquiv g n X κ)).trans
        (A.length_eq g n X κ)
    apply (AC.disjoint_iff g n X γ δ hne).mpr
    apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l α β).mp
    exact actual_full_short_classes_disjoint l.group (e α) (e β)
      ((hLength γ).trans_lt hγ) ((hLength δ).trans_lt hδ) (fun h => hne ((A.primitiveEquiv g n X).injective (e.injective h)))

end WP.V5.Stage1.CollarLifted
