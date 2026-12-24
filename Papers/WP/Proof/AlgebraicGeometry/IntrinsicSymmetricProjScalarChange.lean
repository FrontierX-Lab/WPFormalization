import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricPresentationScalarChange
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIncidenceIntrinsicProj

/-! The actual intrinsic module projectivization commutes with change of affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 1024

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable (R S M : Type) [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M] [Module R M]

private abbrev N := S ⊗[R] M
private abbrev G := symmetricPresentationGrading R M
private abbrev G' := fun i => (G R M i).baseChange S
private abbrev H := symmetricPresentationGrading S (N R S M)

local instance intrinsicScalarOriginalGrading : GradedAlgebra (G R M) := symmetricPresentation_gradedAlgebra R M
local instance intrinsicScalarTargetGrading : GradedAlgebra (H R S M) := symmetricPresentation_gradedAlgebra S (N R S M)

private def intrinsicProjScalarIso : Proj (G' R S M) ≅ intrinsicSymmetricProj S (N R S M) :=
  projectiveIsoOfDegreeAgreement (symmetricPresentationScalarChange R S M).toRingEquiv
    (symmetricPresentationScalarChange_mem_iff R S M)

set_option maxHeartbeats 1600000 in
private theorem intrinsicProjScalarIso_over :
    (intrinsicProjScalarIso R S M).hom ≫ intrinsicSymmetricProj_toBase S (N R S M) =
      gradedProjToCoefficients (R := S) (A := S ⊗[R] SymmetricPresentation R M) (G' R S M) := by
  let a : S →+* G' R S M 0 := algebraMap S (G' R S M 0)
  let b : S →+* H R S M 0 := algebraMap S (H R S M 0)
  have hCoeff (r : S) :
      symmetricPresentationScalarChange R S M (a r).val = (b r).val := by
    change symmetricPresentationScalarChange R S M
      (algebraMap S (S ⊗[R] SymmetricPresentation R M) r) =
        algebraMap S (SymmetricPresentation S (N R S M)) r
    exact (symmetricPresentationScalarChange R S M).commutes r
  change (intrinsicProjScalarIso R S M).hom ≫ Proj.toSpecZero (H R S M) ≫
      Spec.map (CommRingCat.ofHom b) =
    Proj.toSpecZero (G' R S M) ≫ Spec.map (CommRingCat.ofHom a)
  exact @projectiveIsoOfDegreeAgreement_over
    (S ⊗[R] SymmetricPresentation R M) (SymmetricPresentation S (N R S M))
    (Submodule S (S ⊗[R] SymmetricPresentation R M)) (Submodule S (SymmetricPresentation S (N R S M)))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (G' R S M) (H R S M) inferInstance inferInstance S inferInstance
    (symmetricPresentationScalarChange R S M).toRingEquiv
    (symmetricPresentationScalarChange_mem_iff R S M) a b hCoeff

/-- The map on the actual projective schemes of the original module and its scalar extension. -/
def intrinsicSymmetricProjScalarChange : intrinsicSymmetricProj S (N R S M) ⟶ intrinsicSymmetricProj R M :=
  (intrinsicProjScalarIso R S M).inv ≫ gradedProjScalarChange (S := S) (G R M)

/-- The intrinsic projectivization of the actual original module commutes with arbitrary
affine base change on models and their exact coefficient morphisms. -/
theorem intrinsicSymmetricProjScalarChange_isPullback :
    IsPullback (intrinsicSymmetricProjScalarChange R S M) (intrinsicSymmetricProj_toBase S (N R S M))
      (intrinsicSymmetricProj_toBase R M) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  have hGen (i : ℕ) : G R M i = G R M 1 ^ i :=
    polynomialQuotient_component_pow (symmetricLinearityIdeal R M) i
  have h := gradedProjScalarChange_isPullback (S := S) (G R M) hGen
  change IsPullback (gradedProjScalarChange (S := S) (G R M))
    (gradedProjToCoefficients (R := S) (A := S ⊗[R] SymmetricPresentation R M) (G' R S M))
    (intrinsicSymmetricProj_toBase R M) (Spec.map (CommRingCat.ofHom (algebraMap R S))) at h
  refine h.of_iso (intrinsicProjScalarIso R S M) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp [intrinsicSymmetricProjScalarChange]
  · simpa only [Iso.refl_hom, Category.comp_id] using (intrinsicProjScalarIso_over R S M).symm

end WP.AlgebraicGeometry
