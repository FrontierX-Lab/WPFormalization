import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateArea
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ReferenceCutModel
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Spectral.QuotientConjugacyProof
open scoped UpperHalfPlane MatrixGroups

/-- A full ACTUAL PSL group conjugacy gives a homeomorphism of the SAME
complete SL quotients through their coherent lifts. Spin choices need not
be equated as matrix subgroups, and no PGL conjugator is promoted to PSL. -/
def completeLiftedConjugacy (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    SLQuotient Gamma lGamma ≃ₜ SLQuotient Lambda lLambda :=
  (liftHomeomorph Gamma lGamma).trans <|
    ({ toEquiv := conjugatePointEquiv Gamma Lambda C hC
       continuous_toFun := continuous_conjugatePoint Gamma Lambda C hC
       continuous_invFun := continuous_conjugatePoint Lambda Gamma C⁻¹
         (conjugate_map_inverse Gamma Lambda C hC) } : _ ≃ₜ _).trans (liftHomeomorph Lambda lLambda).symm

theorem completeLiftedConjugacy_projection (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) (z : ℍ) :
    completeLiftedConjugacy Gamma Lambda lGamma lLambda C hC
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection lGamma.group z)=
        WP.Geometry.HyperbolicModel.OrbitSurface.projection lLambda.group (C • z) := by
  change (liftHomeomorph Lambda lLambda).symm
    ((liftHomeomorph Lambda lLambda) (WP.Geometry.HyperbolicModel.OrbitSurface.projection lLambda.group (C • z)))=_
  exact (liftHomeomorph Lambda lLambda).symm_apply_apply _

/-- Full actual area transport, including infinite-area complete funnels.
Both native geometric specifications are constructed from the given actual
coherent lifts; area preservation is NOT an assumed dictionary field. -/
theorem completeLiftedConjugacy_measurePreserving (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    [DiscreteTopology lGamma.group] [IsCancelSMul lGamma.group ℍ]
    [DiscreteTopology lLambda.group] [IsCancelSMul lLambda.group ℍ] :
    MeasurePreserving (completeLiftedConjugacy Gamma Lambda lGamma lLambda C hC)
      (WP.Geometry.HyperbolicModel.OrbitSurface.area lGamma.group)
      (WP.Geometry.HyperbolicModel.OrbitSurface.area lLambda.group) := by
  have h0 := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Gamma lGamma
  have h1 := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Lambda lLambda
  have hInv : MeasurePreserving (liftHomeomorph Lambda lLambda).symm (area Lambda)
      (WP.Geometry.HyperbolicModel.OrbitSurface.area lLambda.group) :=
    MeasurePreserving.symm (liftHomeomorph Lambda lLambda).toMeasurableEquiv h1
  have hc := conjugatePoint_measurePreserving Gamma Lambda C hC
    (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift Gamma lGamma)
    (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift Lambda lLambda)
  exact hInv.comp (hc.comp h0)

/-- The COMPLETE quotient map preserves the actual quotient metric. This is
not an assertion that a subsequent injective map into the finite-area
ambient surface preserves every global restricted distance. -/
theorem completeLiftedConjugacy_isometry (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    [DiscreteTopology lGamma.group] [DiscreteTopology lLambda.group] :
    Isometry (completeLiftedConjugacy Gamma Lambda lGamma lLambda C hC) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective lGamma.group x
  obtain ⟨w,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective lGamma.group y
  rw [completeLiftedConjugacy_projection,completeLiftedConjugacy_projection,
    lift_distance Lambda lLambda,lift_distance Gamma lGamma]
  exact conjugate_orbitDistance Gamma Lambda C hC z w

end WP.V5.Stage1.ReferenceCutModel
