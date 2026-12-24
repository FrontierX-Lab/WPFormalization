import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeGradedIncidence
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Scalar change of the homogeneous incidence presentation of the actual node expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance changedIncidenceOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v

variable (S : Type*) [CommRing S] [Algebra (A u v) S]

private abbrev ambientGrading (R : Type*) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R

local instance (R : Type*) [CommRing R] : GradedAlgebra (ambientGrading R) := MvPolynomial.gradedAlgebra

local instance changedIncidenceOriginalAlgebraCommRing : CommRing (GradedIncidenceAlgebra u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

private abbrev polyMap : GradedIncidenceAmbient u v →+* MvPolynomial (Fin 2) S :=
  MvPolynomial.map (algebraMap (A u v) S)

/-- The original homogeneous relations extended along a map of coefficient rings. -/
def extendedGradedIncidenceIdeal : Ideal (MvPolynomial (Fin 2) S) :=
  (gradedIncidenceIdeal u v).map (polyMap u v S)

/-- The homogeneous relations remain homogeneous over the changed coefficients. -/
theorem extendedGradedIncidenceIdeal_homogeneous :
    (extendedGradedIncidenceIdeal u v S).IsHomogeneous (ambientGrading S) := by
  obtain ⟨E, hE⟩ := (Ideal.IsHomogeneous.iff_exists (ambientGrading (A u v)) (gradedIncidenceIdeal u v)).mp
    (gradedIncidenceIdeal_homogeneous u v)
  have hMap : extendedGradedIncidenceIdeal u v S =
      Ideal.span (polyMap u v S '' ((↑) '' E)) := by
    change (gradedIncidenceIdeal u v).map (polyMap u v S) = _
    rw [hE, Ideal.map_span]
  rw [hMap]
  apply Ideal.homogeneous_span
  rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
  obtain ⟨n, hn⟩ := p.property
  exact ⟨n, MvPolynomial.IsHomogeneous.map hn _⟩

/-- The graded incidence ring over the changed coefficients. -/
abbrev ExtendedGradedIncidenceAlgebra := MvPolynomial (Fin 2) S ⧸ extendedGradedIncidenceIdeal u v S

/-- The homogeneous components of the extended projective presentation. -/
def extendedGradedIncidenceGrading : ℕ → Submodule S (ExtendedGradedIncidenceAlgebra u v S) :=
  HomogeneousQuotient.component (ambientGrading S) (extendedGradedIncidenceIdeal u v S)

scoped instance extendedGradedIncidenceQuotientGradedAlgebra :
    GradedAlgebra (extendedGradedIncidenceGrading u v S) :=
  HomogeneousQuotient.quotientGradedAlgebra _ _ (extendedGradedIncidenceIdeal_homogeneous u v S)

private abbrev polynomialBaseChange : S ⊗[A u v] GradedIncidenceAmbient u v ≃ₐ[S] MvPolynomial (Fin 2) S :=
  MvPolynomial.algebraTensorAlgEquiv (A u v) S

private theorem changedIdeal_eq_tensorIdeal :
    extendedGradedIncidenceIdeal u v S =
      ((gradedIncidenceIdeal u v).map (Algebra.TensorProduct.includeRight (R := A u v) (A := S))).map
        (polynomialBaseChange u v S).toRingHom := by
  let includeOriginalPolynomial : GradedIncidenceAmbient u v →+* S ⊗[A u v] GradedIncidenceAmbient u v :=
    Algebra.TensorProduct.includeRight.toRingHom
  let changeCoefficients : S ⊗[A u v] GradedIncidenceAmbient u v →+* MvPolynomial (Fin 2) S :=
    (polynomialBaseChange u v S).toRingHom
  change (gradedIncidenceIdeal u v).map (polyMap u v S) =
    ((gradedIncidenceIdeal u v).map includeOriginalPolynomial).map changeCoefficients
  rw [Ideal.map_map includeOriginalPolynomial changeCoefficients]
  have he : polyMap u v S = changeCoefficients.comp includeOriginalPolynomial := by
    apply RingHom.ext
    intro p
    change polyMap u v S p = polynomialBaseChange u v S ((1 : S) ⊗ₜ[A u v] p)
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rw [he]

/-- The changed incidence quotient is precisely the scalar extension of the original quotient. -/
def gradedIncidenceAlgebraScalarChange :
    S ⊗[A u v] GradedIncidenceAlgebra u v ≃ₐ[S] ExtendedGradedIncidenceAlgebra u v S :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := A u v) S (GradedIncidenceAmbient u v) S
    (gradedIncidenceIdeal u v)).trans (Ideal.quotientEquivAlg _ _ (polynomialBaseChange u v S)
      (changedIdeal_eq_tensorIdeal u v S))

/-- On representatives the original polynomial coefficients are changed coefficient by coefficient. -/
theorem gradedIncidenceAlgebraScalarChange_tmul (s : S) (p : GradedIncidenceAmbient u v) :
    gradedIncidenceAlgebraScalarChange u v S (s ⊗ₜ[A u v] Ideal.Quotient.mk (gradedIncidenceIdeal u v) p) =
      Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (s • polyMap u v S p) := by
  rw [gradedIncidenceAlgebraScalarChange, AlgEquiv.trans_apply, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  rw [Ideal.quotientEquivAlg_mk, MvPolynomial.algebraTensorAlgEquiv_tmul]

/-- The scalar extension preserves every homogeneous degree of the actual incidence algebra. -/
theorem gradedIncidenceAlgebraScalarChange_mem (n : ℕ) (s : S) {a : GradedIncidenceAlgebra u v}
    (ha : a ∈ gradedIncidenceGrading u v n) :
    gradedIncidenceAlgebraScalarChange u v S (s ⊗ₜ[A u v] a) ∈ extendedGradedIncidenceGrading u v S n := by
  obtain ⟨p, hp, rfl⟩ := ha
  change gradedIncidenceAlgebraScalarChange u v S
    (s ⊗ₜ[A u v] Ideal.Quotient.mk (gradedIncidenceIdeal u v) p) ∈ extendedGradedIncidenceGrading u v S n
  rw [gradedIncidenceAlgebraScalarChange_tmul]
  have hMap : polyMap u v S p ∈ ambientGrading S n := MvPolynomial.IsHomogeneous.map hp _
  exact ⟨s • polyMap u v S p, (ambientGrading S n).smul_mem s hMap, rfl⟩

/-- The changed degree-one coordinates are the original incidence coordinates after scalar change. -/
theorem gradedIncidenceAlgebraScalarChange_variable (i : Fin 2) :
    gradedIncidenceAlgebraScalarChange u v S
        ((1 : S) ⊗ₜ[A u v] Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)) =
      Ideal.Quotient.mk (extendedGradedIncidenceIdeal u v S) (MvPolynomial.X i) := by
  rw [gradedIncidenceAlgebraScalarChange_tmul, one_smul, MvPolynomial.map_X]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
