import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjRestriction
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricPresentationScalarChange
import Papers.WP.Proof.AlgebraicGeometry.SymmetricPresentationNaturality
import Papers.WP.Proof.AlgebraicGeometry.GradedProjMapComparison

/-! A literal semilinear restriction that presents scalar extension is a Cartesian
restriction of the actual projective scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct WP.Geometry
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]

private abbrev G := symmetricPresentationGrading R M
private abbrev H := symmetricPresentationGrading S N
private abbrev Gₛ := fun i => (G (R := R) (M := M) i).baseChange S
private abbrev Q := SymmetricPresentation R M
private abbrev Q' := SymmetricPresentation S N

local instance scalarRestrictionOriginalGrading : GradedAlgebra (G (R := R) (M := M)) :=
  symmetricPresentation_gradedAlgebra R M
local instance scalarRestrictionTargetGrading : GradedAlgebra (H (S := S) (N := N)) :=
  symmetricPresentation_gradedAlgebra S N

private def presentationRestrictionEquiv (e : S ⊗[R] M ≃ₗ[S] N) :
    S ⊗[R] Q (R := R) (M := M) ≃ₐ[S] Q' (S := S) (N := N) :=
  (symmetricPresentationScalarChange R S M).trans (symmetricPresentationLinearEquiv e)

private theorem presentationRestrictionEquiv_mem_iff (e : S ⊗[R] M ≃ₗ[S] N) (i : ℕ)
    (x : S ⊗[R] Q (R := R) (M := M)) :
    presentationRestrictionEquiv e x ∈ H (S := S) (N := N) i ↔ x ∈ Gₛ (R := R) (S := S) (M := M) i :=
  (symmetricPresentationLinearEquiv_mem_iff e i (symmetricPresentationScalarChange R S M x)).trans
    (symmetricPresentationScalarChange_mem_iff R S M i x)

private theorem presentationRestrictionRingHom_eq (l : M →ₛₗ[algebraMap R S] N)
    (e : S ⊗[R] M ≃ₗ[S] N) (h : ∀ m : M, e ((1 : S) ⊗ₜ[R] m) = l m) :
    symmetricPresentationSemilinear (algebraMap R S) l =
      (presentationRestrictionEquiv e).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := S)).toRingHom := by
  apply symmetricPresentationRingHom_ext
  · intro r
    rw [symmetricPresentationSemilinear_coeff]
    change _ = presentationRestrictionEquiv e ((1 : S) ⊗ₜ[R] algebraMap R (Q (R := R) (M := M)) r)
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact ((presentationRestrictionEquiv e).commutes (algebraMap R S r)).symm
  · intro m
    rw [symmetricPresentationSemilinear_generator]
    change _ = presentationRestrictionEquiv e ((1 : S) ⊗ₜ[R] symmetricPresentationGenerator R M m)
    rw [presentationRestrictionEquiv, AlgEquiv.trans_apply, symmetricPresentationScalarChange_tmul_generator]
    change _ = symmetricPresentationMap e.toLinearMap (symmetricPresentationGenerator S (S ⊗[R] M) ((1 : S) ⊗ₜ[R] m))
    rw [symmetricPresentationMap_generator]
    exact congrArg (symmetricPresentationGenerator S N) (h m).symm

/-- A presentation of scalar extension through the genuine module restriction gives
the Cartesian square for the corresponding literal projective restriction map. -/
theorem intrinsicSymmetricProjRestriction_isPullback (l : M →ₛₗ[algebraMap R S] N)
    (hl : Submodule.span S (Set.range l) = ⊤)
    (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ m : M, e ((1 : S) ⊗ₜ[R] m) = l m) :
    IsPullback (intrinsicSymmetricProjRestriction (algebraMap R S) l hl)
      (intrinsicSymmetricProj_toBase S N) (intrinsicSymmetricProj_toBase R M)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let eₐ := presentationRestrictionEquiv e
  let hGrade := presentationRestrictionEquiv_mem_iff e
  let E := projectiveIsoOfDegreeAgreement
    (G := Gₛ (R := R) (S := S) (M := M)) (H := H (S := S) (N := N))
    eₐ.toRingEquiv hGrade
  have hCoeff : E.hom ≫ intrinsicSymmetricProj_toBase S N =
      gradedProjToCoefficients (R := S) (A := S ⊗[R] Q (R := R) (M := M)) (Gₛ (R := R) (S := S) (M := M)) := by
    change _ ≫ gradedProjToCoefficients (R := S) (A := Q' (S := S) (N := N)) (H (S := S) (N := N)) = _
    exact @gradedProjAlgebraEquiv_over S (S ⊗[R] Q (R := R) (M := M)) (Q' (S := S) (N := N))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (Gₛ (R := R) (S := S) (M := M)) (H (S := S) (N := N)) inferInstance inferInstance eₐ hGrade
  have hComp : E.inv ≫ gradedProjScalarChange (S := S) (G (R := R) (M := M)) =
      intrinsicSymmetricProjRestriction (algebraMap R S) l hl := by
    have hE := @gradedProjAlgebraEquiv_inv S (S ⊗[R] Q (R := R) (M := M)) (Q' (S := S) (N := N))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (Gₛ (R := R) (S := S) (M := M)) (H (S := S) (N := N)) inferInstance inferInstance eₐ hGrade
    change E.inv = _ at hE
    rw [hE]
    unfold gradedProjScalarChange intrinsicSymmetricProjRestriction
    rw [← Proj.map_comp]
    apply gradedProjMap_eq
    intro x
    exact (RingHom.congr_fun (presentationRestrictionRingHom_eq l e he) x).symm
  have hGen (i : ℕ) : G (R := R) (M := M) i = G (R := R) (M := M) 1 ^ i :=
    polynomialQuotient_component_pow (symmetricLinearityIdeal R M) i
  have h := gradedProjScalarChange_isPullback (S := S) (G (R := R) (M := M)) hGen
  change IsPullback (gradedProjScalarChange (S := S) (G (R := R) (M := M))) _
    (intrinsicSymmetricProj_toBase R M) _ at h
  refine h.of_iso E (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [← hComp, E.hom_inv_id_assoc]
    rfl
  · simpa only [Iso.refl_hom, Category.comp_id] using hCoeff.symm

end WP.AlgebraicGeometry
