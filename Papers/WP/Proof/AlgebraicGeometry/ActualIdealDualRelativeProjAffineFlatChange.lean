import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealDualRelativeProj
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjScalarChange
import Papers.WP.Proof.AlgebraicGeometry.SymmetricPresentationNaturality

/-! The literal global marked Proj pulled to any actual affine flat chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (U : X.affineOpens)
private abbrev R := Γ(X, U.val)

variable (S : Type) [CommRing S] [Algebra (R U) S] [Module.Flat (R U) S]

private abbrev D := Module.Dual (R U) (I.ideal U)
private abbrev J := (I.ideal U).map (algebraMap (R U) S)
private abbrev D' := Module.Dual S (J I U S)

private def scalarDualEquiv : S ⊗[R U] D I U ≃ₗ[S] D' I U S := by
  have : IsNoetherianRing (R U) := IsLocallyNoetherian.component_noetherian U
  let : Module.FinitePresentation (R U) (I.ideal U) := Module.finitePresentation_of_finite _ _
  exact flatIdealDualBaseChange (S := S) (I.ideal U)

local instance originalSymmetricDualChartGrading :
    GradedAlgebra (symmetricPresentationGrading S (S ⊗[R U] D I U)) :=
  symmetricPresentation_gradedAlgebra _ _
local instance extendedSymmetricDualChartGrading :
    GradedAlgebra (symmetricPresentationGrading S (D' I U S)) :=
  symmetricPresentation_gradedAlgebra _ _

private def dualProjIso :
    intrinsicSymmetricProj S (S ⊗[R U] D I U) ≅ intrinsicSymmetricProj S (D' I U S) := by
  exact (projectiveIsoOfDegreeAgreement (symmetricPresentationLinearEquiv (scalarDualEquiv I U S)).toRingEquiv
    (symmetricPresentationLinearEquiv_mem_iff (scalarDualEquiv I U S)))

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
private theorem dualProjIso_over :
    (dualProjIso I U S).hom ≫ intrinsicSymmetricProj_toBase S (D' I U S) =
      intrinsicSymmetricProj_toBase S (S ⊗[R U] D I U) := by
  let E := symmetricPresentationLinearEquiv (scalarDualEquiv I U S)
  have h := gradedProjAlgebraEquiv_over E (symmetricPresentationLinearEquiv_mem_iff (scalarDualEquiv I U S))
  exact h

/-- The actual Proj of the dual of the extended ideal maps back to the
original global Proj through its given affine open. -/
def actualIdealDualRelativeProj_affineFlatChange :
    intrinsicSymmetricProj S (D' I U S) ⟶ actualIdealDualRelativeProj I :=
  (dualProjIso I U S).inv ≫ intrinsicSymmetricProjScalarChange (R U) S (D I U) ≫
    colimit.ι (actualAffineIdealDualProjDiagram I) U

/-- The actual intrinsic global Proj pulled to a flat affine chart is precisely
the projective spectrum of the dual of the actual extended ideal. -/
theorem actualIdealDualRelativeProj_affineFlatChange_isPullback :
    IsPullback (actualIdealDualRelativeProj_affineFlatChange I U S)
      (intrinsicSymmetricProj_toBase S (D' I U S)) (actualIdealDualRelativeProj_toBase I)
      (Spec.map (CommRingCat.ofHom (algebraMap (R U) S)) ≫ U.property.fromSpec) := by
  have hLocal := intrinsicSymmetricProjScalarChange_isPullback (R U) S (D I U)
  have h' : IsPullback ((dualProjIso I U S).inv ≫ intrinsicSymmetricProjScalarChange (R U) S (D I U))
      (intrinsicSymmetricProj_toBase S (D' I U S)) (actualAffineIdealDualProj_toBase I U)
      (Spec.map (CommRingCat.ofHom (algebraMap (R U) S))) := by
    refine hLocal.of_iso (dualProjIso I U S) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id] using (dualProjIso_over I U S).symm
  simpa only [actualIdealDualRelativeProj_affineFlatChange, Category.assoc] using
    h'.paste_horiz (actualIdealDualRelativeProj_chart_isPullback I U)

end WP.AlgebraicGeometry.MarkedCurves
