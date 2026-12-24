import Papers.WP.Proof.Geometry.Node.HomogeneousQuotientGrading
import Papers.WP.Proof.Geometry.Node.SurjectiveGradedProjClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The actual projective cubic of the short Weierstrass equation over its coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

abbrev Ambient := MvPolynomial (Fin 3) R
abbrev ambientGrading := MvPolynomial.homogeneousSubmodule (Fin 3) R

scoped instance ambientGradedAlgebra : GradedAlgebra (ambientGrading R) := MvPolynomial.gradedAlgebra

open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The homogeneous short Weierstrass equation in the actual parameter plane. -/
def equation : Ambient R := X 1 ^ 2 * X 2 - X 0 ^ 3 - C A * X 0 * X 2 ^ 2 - C B * X 2 ^ 3

theorem equation_homogeneous : (equation R A B).IsHomogeneous 3 := by
  have hx := isHomogeneous_X R (0 : Fin 3)
  have hy := isHomogeneous_X R (1 : Fin 3)
  have hz := isHomogeneous_X R (2 : Fin 3)
  exact (((hy.pow 2).mul hz).sub (hx.pow 3)).sub
    (((isHomogeneous_C (Fin 3) A).mul hx).mul (hz.pow 2)) |>.sub
      ((isHomogeneous_C (Fin 3) B).mul (hz.pow 3))

def equationIdeal : Ideal (Ambient R) := Ideal.span {equation R A B}
abbrev CoordinateRing := Ambient R ⧸ equationIdeal R A B

theorem equationIdeal_homogeneous : (equationIdeal R A B).IsHomogeneous (ambientGrading R) := by
  apply Ideal.homogeneous_span
  intro f h
  rcases Set.mem_singleton_iff.mp h with rfl
  exact ⟨3, equation_homogeneous R A B⟩

def grading : ℕ → Submodule R (CoordinateRing R A B) :=
  WP.Geometry.HomogeneousQuotient.component (ambientGrading R) (equationIdeal R A B)

scoped instance quotientGradedAlgebra : GradedAlgebra (grading R A B) :=
  WP.Geometry.HomogeneousQuotient.quotientGradedAlgebra _ _ (equationIdeal_homogeneous R A B)

def variableClass (i : Fin 3) : CoordinateRing R A B := Ideal.Quotient.mk (equationIdeal R A B) (X i)

theorem variableClass_degree_one (i : Fin 3) : variableClass R A B i ∈ grading R A B 1 :=
  ⟨X i, isHomogeneous_X R i, rfl⟩

theorem equation_in_coordinateRing :
    variableClass R A B 1 ^ 2 * variableClass R A B 2 - variableClass R A B 0 ^ 3 -
      algebraMap R (CoordinateRing R A B) A * variableClass R A B 0 * variableClass R A B 2 ^ 2 -
      algebraMap R (CoordinateRing R A B) B * variableClass R A B 2 ^ 3 = 0 := by
  have h : Ideal.Quotient.mk (equationIdeal R A B) (equation R A B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hScalar (r : R) :
      algebraMap R (CoordinateRing R A B) r = Ideal.Quotient.mk (equationIdeal R A B) (C r) := rfl
  rw [hScalar A, hScalar B]
  simpa only [equation, map_sub, map_mul, map_pow, variableClass] using h

scoped instance degreeZeroScalarTower : IsScalarTower R (grading R A B 0) (CoordinateRing R A B) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem degreeZero_algebraMap_surjective : Function.Surjective (algebraMap R (grading R A B 0)) := by
  intro a
  obtain ⟨p, hp, ha⟩ := a.property
  have hp0 : p.totalDegree = 0 := (totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp
  have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
  refine ⟨p.coeff 0, Subtype.ext ?_⟩
  change Ideal.Quotient.mk (equationIdeal R A B) (C (p.coeff 0)) = a.val
  exact (congrArg (Ideal.Quotient.mk (equationIdeal R A B)) hpC.symm).trans ha

scoped instance coordinateRingFiniteType : Algebra.FiniteType R (CoordinateRing R A B) := by infer_instance

scoped instance degreeZeroFiniteType : Algebra.FiniteType (grading R A B 0) (CoordinateRing R A B) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

/-- The actual `Proj` of the homogeneous short Weierstrass coordinate ring. -/
abbrev projectiveCurve : Scheme := Proj (grading R A B)

/-- The structure morphism of the actual projective cubic to its coefficient base. -/
def toBase : projectiveCurve R A B ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (grading R A B) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (grading R A B 0)))

theorem toBase_isProper : IsProper (toBase R A B) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (grading R A B 0)))
  let : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ (degreeZero_algebraMap_surjective R A B)
  exact inferInstanceAs (IsProper (Proj.toSpecZero (grading R A B) ≫ f))

abbrev plane : Scheme := Proj (ambientGrading R)

def quotientGraded : ambientGrading R →+*ᵍ grading R A B where
  __ := Ideal.Quotient.mk (equationIdeal R A B)
  map_mem {_i} {p} hp := ⟨p, hp, rfl⟩

theorem quotientGraded_surjective : Function.Surjective (quotientGraded R A B) := Ideal.Quotient.mk_surjective

theorem quotientGraded_relevant : HomogeneousIdeal.irrelevant (grading R A B) ≤
    (HomogeneousIdeal.irrelevant (ambientGrading R)).map (quotientGraded R A B) :=
  WP.Geometry.SurjectiveGradedProj.relevant _ (quotientGraded_surjective R A B)

/-- The genuine inclusion of the cubic into the projective coefficient plane. -/
def embedding : projectiveCurve R A B ⟶ plane R :=
  Proj.map (quotientGraded R A B) (quotientGraded_relevant R A B)

theorem embedding_isClosedImmersion : IsClosedImmersion (embedding R A B) :=
  WP.Geometry.SurjectiveGradedProj.map_isClosedImmersion _ (quotientGraded_surjective R A B)

theorem embedding_range : Set.range (embedding R A B) =
    ProjectiveSpectrum.zeroLocus (ambientGrading R) (equationIdeal R A B) := by
  change Set.range (ProjectiveSpectrum.comap (quotientGraded R A B) (quotientGraded_relevant R A B)) = _
  rw [WP.Geometry.SurjectiveGradedProj.range_comap _ (quotientGraded_surjective R A B)]
  congr 1
  ext f
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The universal short cubic is the actual `Proj` over the two original coefficient variables. -/
abbrev universalShortWeierstrassCurve (S : Type*) [CommRing S] :=
  projectiveCurve (MvPolynomial (Fin 2) S) (X 0) (X 1)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
