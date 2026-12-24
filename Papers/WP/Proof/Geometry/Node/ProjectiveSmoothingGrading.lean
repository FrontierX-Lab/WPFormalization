import Papers.WP.Proof.Geometry.Node.HomogeneousQuotientGrading
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.FiniteType

/-! The actual homogeneous smoothing ring B[X,Y,Z]/(XY-TZ²), B=K[T].
The parameter has degree zero; only the three projective variables have degree one. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open MvPolynomial
variable (K : Type*) [CommRing K]

abbrev Base := Polynomial K
abbrev Ambient := MvPolynomial (Fin 3) (Base K)
abbrev ambientGrading := MvPolynomial.homogeneousSubmodule (Fin 3) (Base K)
scoped instance ambientGradedAlgebra : GradedAlgebra (ambientGrading K) :=
  MvPolynomial.gradedAlgebra
open scoped WP.Geometry.ProjectiveSmoothing

def equation : Ambient K := X 0 * X 1 - C Polynomial.X * X 2 ^ 2
def equationIdeal : Ideal (Ambient K) := Ideal.span {equation K}
abbrev CoordinateRing := Ambient K ⧸ equationIdeal K

theorem equation_homogeneous : (equation K).IsHomogeneous 2 := by
  apply ((isHomogeneous_X (Base K) (0 : Fin 3)).mul
    (isHomogeneous_X (Base K) (1 : Fin 3))).sub
  simpa only [zero_add, mul_one] using
    (isHomogeneous_C (Fin 3) (Polynomial.X : Base K)).mul
      ((isHomogeneous_X (Base K) (2 : Fin 3)).pow 2)

theorem equationIdeal_homogeneous : (equationIdeal K).IsHomogeneous (ambientGrading K) := by
  apply Ideal.homogeneous_span
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  exact ⟨2, equation_homogeneous K⟩

def grading : ℕ → Submodule (Base K) (CoordinateRing K) :=
  HomogeneousQuotient.component (ambientGrading K) (equationIdeal K)
scoped instance quotientGradedAlgebra : GradedAlgebra (grading K) :=
  HomogeneousQuotient.quotientGradedAlgebra _ _ (equationIdeal_homogeneous K)
open scoped WP.Geometry.ProjectiveSmoothing

def variableClass (i : Fin 3) : CoordinateRing K := Ideal.Quotient.mk (equationIdeal K) (X i)
theorem variableClass_degree_one (i : Fin 3) : variableClass K i ∈ grading K 1 :=
  ⟨X i, isHomogeneous_X (Base K) i, rfl⟩

theorem x_mul_y : variableClass K 0 * variableClass K 1 =
    algebraMap (Base K) (CoordinateRing K) Polynomial.X * variableClass K 2 ^ 2 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (equationIdeal K) (equation K) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

scoped instance degreeZeroScalarTower :
    IsScalarTower (Base K) (grading K 0) (CoordinateRing K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem degreeZero_algebraMap_surjective :
    Function.Surjective (algebraMap (Base K) (grading K 0)) := by
  intro a
  rcases a.property with ⟨p, hp, hpa⟩
  have hp0 : p.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp
  have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
  refine ⟨p.coeff 0, Subtype.ext ?_⟩
  change Ideal.Quotient.mk (equationIdeal K) (C (p.coeff 0)) = a.val
  exact (congrArg (Ideal.Quotient.mk (equationIdeal K)) hpC.symm).trans hpa

scoped instance coordinateRingFiniteType : Algebra.FiniteType (Base K) (CoordinateRing K) := by
  infer_instance
scoped instance degreeZeroFiniteType : Algebra.FiniteType (grading K 0) (CoordinateRing K) :=
  Algebra.FiniteType.of_restrictScalars_finiteType (Base K) _ _

end WP.Geometry.ProjectiveSmoothing
