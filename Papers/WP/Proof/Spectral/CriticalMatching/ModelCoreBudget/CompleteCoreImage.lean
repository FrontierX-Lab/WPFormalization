import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.LiftedConjugacy
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ModelCoreBudget
open Set Metric
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.ReferenceCutModel
open WP.V5.Spectral.QuotientConjugacyProof
open scoped UpperHalfPlane MatrixGroups

/-- The same full ACTUAL group conjugacy carries the actual projected
Nielsen core through both coherent lifts. No core-preservation field occurs. -/
theorem completeLiftedConjugacy_core_image (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    completeLiftedConjugacy Gamma Lambda lGamma lLambda C hC ''
      (OrbitSurface.projection lGamma.group '' CoreCover.coreDomain Gamma.val.group)=
        OrbitSurface.projection lLambda.group '' CoreCover.coreDomain Lambda.val.group := by
  rw [conjugate_coreDomain Gamma Lambda C hC,image_image,image_image]
  apply image_congr
  intro z _hz
  exact completeLiftedConjugacy_projection Gamma Lambda lGamma lLambda C hC z

/-- COMPLETE intrinsic core distance is preserved, rather than replaced by
an ambient restricted metric. This transports the model support budget. -/
theorem completeLiftedConjugacy_infDist_core (Gamma Lambda : SurfaceGroup)
    (lGamma : SL2Lift (Deck Gamma)) (lLambda : SL2Lift (Deck Lambda)) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    [DiscreteTopology lGamma.group] [DiscreteTopology lLambda.group]
    (p : SLQuotient Gamma lGamma) :
    Metric.infDist (completeLiftedConjugacy Gamma Lambda lGamma lLambda C hC p)
      (OrbitSurface.projection lLambda.group '' CoreCover.coreDomain Lambda.val.group)=
        Metric.infDist p (OrbitSurface.projection lGamma.group '' CoreCover.coreDomain Gamma.val.group) := by
  rw [←completeLiftedConjugacy_core_image Gamma Lambda lGamma lLambda C hC]
  exact Metric.infDist_image (completeLiftedConjugacy_isometry Gamma Lambda lGamma lLambda C hC)

end WP.V5.Stage1.ModelCoreBudget
