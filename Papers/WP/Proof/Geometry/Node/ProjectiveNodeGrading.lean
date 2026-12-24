import Papers.WP.Proof.Geometry.Node.HomogeneousQuotientGrading
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.FiniteType

/-! The standard total-degree graded coordinate ring K[X,Y,Z]/(XY).
The grading is proved on the actual quotient, not specified as a field. -/
noncomputable section
namespace WP.Geometry.ProjectiveNode
open MvPolynomial

variable (K : Type*) [CommRing K]

abbrev Ambient := MvPolynomial (Fin 3) K
abbrev ambientGrading := MvPolynomial.homogeneousSubmodule (Fin 3) K

scoped instance ambientGradedAlgebra : GradedAlgebra (ambientGrading K) :=
  MvPolynomial.gradedAlgebra

open scoped WP.Geometry.ProjectiveNode

def equation : Ambient K := X 0 * X 1
def equationIdeal : Ideal (Ambient K) := Ideal.span {equation K}

abbrev CoordinateRing := Ambient K ⧸ equationIdeal K

theorem equationIdeal_homogeneous : (equationIdeal K).IsHomogeneous (ambientGrading K) := by
  apply Ideal.homogeneous_span
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  exact ⟨2, (isHomogeneous_X K (0 : Fin 3)).mul (isHomogeneous_X K (1 : Fin 3))⟩

def grading : ℕ → Submodule K (CoordinateRing K) :=
  HomogeneousQuotient.component (ambientGrading K) (equationIdeal K)

scoped instance quotientGradedAlgebra : GradedAlgebra (grading K) :=
  HomogeneousQuotient.quotientGradedAlgebra _ _ (equationIdeal_homogeneous K)

open scoped WP.Geometry.ProjectiveNode

def variableClass (i : Fin 3) : CoordinateRing K := Ideal.Quotient.mk (equationIdeal K) (X i)

theorem variableClass_degree_one (i : Fin 3) : variableClass K i ∈ grading K 1 :=
  ⟨X i, isHomogeneous_X K i, rfl⟩

theorem x_mul_y : variableClass K 0 * variableClass K 1 = 0 := by
  rw [variableClass, variableClass, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

scoped instance degreeZeroScalarTower : IsScalarTower K (grading K 0) (CoordinateRing K) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem degreeZero_algebraMap_surjective : Function.Surjective (algebraMap K (grading K 0)) := by
  intro a
  rcases a.property with ⟨p, hp, hpa⟩
  have hp0 : p.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp
  have hpC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hp0
  refine ⟨p.coeff 0, Subtype.ext ?_⟩
  change Ideal.Quotient.mk (equationIdeal K) (C (p.coeff 0)) = a.val
  exact (congrArg (Ideal.Quotient.mk (equationIdeal K)) hpC.symm).trans hpa

scoped instance coordinateRingFiniteType : Algebra.FiniteType K (CoordinateRing K) := by
  infer_instance

scoped instance degreeZeroFiniteType : Algebra.FiniteType (grading K 0) (CoordinateRing K) :=
  Algebra.FiniteType.of_restrictScalars_finiteType K _ _

end WP.Geometry.ProjectiveNode
