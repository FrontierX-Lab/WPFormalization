import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceSymmetricAlgebra
import Papers.WP.Proof.Geometry.Node.HomogeneousQuotientGrading
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The actual marked-node incidence symmetric algebra has its projective grading. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance gradedIncidenceOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev x : A u v := nodeQuotient u v (innerX B)
private abbrev y : A u v := nodeQuotient u v (outerY B)
private abbrev U : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C u))
private abbrev V : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C v))

local instance gradedIncidenceOneVariableCommRing : CommRing (Polynomial (A u v)) := Polynomial.commRing
local instance gradedIncidenceBivariateCommRing : CommRing (A u v)[X][Y] := Polynomial.commRing
local instance gradedIncidenceUngradedCommRing : CommRing (IncidenceAlgebra u v) :=
  Ideal.Quotient.commRing (incidenceIdeal u v)

/-- The graded coordinates are the same two homogeneous coordinates of the incidence algebra. -/
abbrev GradedIncidenceAmbient := MvPolynomial (Fin 2) (A u v)

private abbrev ambientGrading := MvPolynomial.homogeneousSubmodule (Fin 2) (A u v)

local instance gradedIncidenceAmbientGradedAlgebra : GradedAlgebra (ambientGrading u v) :=
  MvPolynomial.gradedAlgebra

private def toAmbient : (A u v)[X][Y] ≃ₐ[A u v] GradedIncidenceAmbient u v :=
  Polynomial.Bivariate.equivMvPolynomial (A u v)

/-- The graded incidence ideal is the transport of the actual symmetric-algebra relations. -/
def gradedIncidenceIdeal : Ideal (GradedIncidenceAmbient u v) :=
  (incidenceIdeal u v).map (toAmbient u v).toRingHom

private def equationLeft : GradedIncidenceAmbient u v :=
  MvPolynomial.X 0 * MvPolynomial.C (x u v) - MvPolynomial.X 1 * MvPolynomial.C (U u v)

private def equationRight : GradedIncidenceAmbient u v :=
  MvPolynomial.X 0 * MvPolynomial.C (V u v) - MvPolynomial.X 1 * MvPolynomial.C (y u v)

private theorem gradedIncidenceIdeal_eq_span :
    gradedIncidenceIdeal u v = Ideal.span {equationLeft u v, equationRight u v} := by
  change Ideal.map (toAmbient u v).toRingHom
    (Ideal.span {
      innerX (A u v) * Polynomial.C (Polynomial.C (x u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (U u v)),
      innerX (A u v) * Polynomial.C (Polynomial.C (V u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (y u v))}) = _
  rw [Ideal.map_span, Set.image_pair]
  change Ideal.span {
    toAmbient u v
      (innerX (A u v) * Polynomial.C (Polynomial.C (x u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (U u v))),
    toAmbient u v
      (innerX (A u v) * Polynomial.C (Polynomial.C (V u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (y u v)))} = _
  simp only [toAmbient, equationLeft, equationRight, map_sub, map_mul, innerX, outerY,
    Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.Bivariate.equivMvPolynomial_X,
    Polynomial.Bivariate.equivMvPolynomial_C_C]

private theorem equationLeft_homogeneous : (equationLeft u v).IsHomogeneous 1 := by
  have hl := (MvPolynomial.isHomogeneous_X (A u v) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_C (Fin 2) (x u v))
  have hr := (MvPolynomial.isHomogeneous_X (A u v) (1 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_C (Fin 2) (U u v))
  exact hl.sub hr

private theorem equationRight_homogeneous : (equationRight u v).IsHomogeneous 1 := by
  have hl := (MvPolynomial.isHomogeneous_X (A u v) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_C (Fin 2) (V u v))
  have hr := (MvPolynomial.isHomogeneous_X (A u v) (1 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_C (Fin 2) (y u v))
  exact hl.sub hr

/-- The actual homogeneous incidence relations have degree one. -/
theorem gradedIncidenceIdeal_homogeneous : (gradedIncidenceIdeal u v).IsHomogeneous (ambientGrading u v) := by
  rw [gradedIncidenceIdeal_eq_span]
  apply Ideal.homogeneous_span
  intro p hp
  rcases hp with hp | hp
  · rw [hp]
    exact ⟨1, equationLeft_homogeneous u v⟩
  · rw [Set.mem_singleton_iff] at hp
    rw [hp]
    exact ⟨1, equationRight_homogeneous u v⟩

abbrev GradedIncidenceAlgebra := GradedIncidenceAmbient u v ⧸ gradedIncidenceIdeal u v

local instance gradedIncidenceAlgebraCommRing : CommRing (GradedIncidenceAlgebra u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

/-- The projective grading on the actual quotient of homogeneous incidence relations. -/
def gradedIncidenceGrading : ℕ → Submodule (A u v) (GradedIncidenceAlgebra u v) :=
  HomogeneousQuotient.component (ambientGrading u v) (gradedIncidenceIdeal u v)

scoped instance gradedIncidenceQuotientGradedAlgebra : GradedAlgebra (gradedIncidenceGrading u v) :=
  HomogeneousQuotient.quotientGradedAlgebra _ _ (gradedIncidenceIdeal_homogeneous u v)

private abbrev D := MarkedNodeIdeal u v →ₗ[A u v] A u v

/-- The graded quotient is the actual symmetric algebra of the original marked ideal's dual. -/
def markedNodeDualGradedIncidenceIso : SymmetricAlgebra (A u v) (D u v) ≃ₐ[A u v] GradedIncidenceAlgebra u v :=
  (markedNodeDualSymmetricAlgebraIso u v).trans
    (Ideal.quotientEquivAlg (incidenceIdeal u v) (gradedIncidenceIdeal u v) (toAmbient u v) rfl)

/-- The actual two incidence coordinates have degree one in the projective grading. -/
theorem gradedIncidence_variable_degreeOne (i : Fin 2) :
    Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i) ∈ gradedIncidenceGrading u v 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X (A u v) i, rfl⟩

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
