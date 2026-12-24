import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeGradedIncidence
import Papers.WP.Proof.Geometry.Node.SurjectiveGradedProjClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The projective scheme of the actual marked-node incidence symmetric algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance incidenceProjOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev x : A u v := nodeQuotient u v (innerX B)
private abbrev y : A u v := nodeQuotient u v (outerY B)
private abbrev U : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C u))
private abbrev V : A u v := nodeQuotient u v (Polynomial.C (Polynomial.C v))

local instance incidenceProjOneVariableCommRing : CommRing (Polynomial (A u v)) := Polynomial.commRing
local instance incidenceProjBivariateCommRing : CommRing (A u v)[X][Y] := Polynomial.commRing

local instance incidenceProjAlgebraCommRing : CommRing (GradedIncidenceAlgebra u v) :=
  Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

private def ambientAugmentation : GradedIncidenceAmbient u v →ₐ[A u v] A u v :=
  MvPolynomial.aeval fun _ : Fin 2 => 0

private def incidenceAugmentation : GradedIncidenceAlgebra u v →ₐ[A u v] A u v :=
  Ideal.Quotient.liftₐ (gradedIncidenceIdeal u v) (ambientAugmentation u v) (by
    change gradedIncidenceIdeal u v ≤ RingHom.ker (ambientAugmentation u v).toRingHom
    change Ideal.map (Polynomial.Bivariate.equivMvPolynomial (A u v)).toRingHom
      (Ideal.span {
        innerX (A u v) * Polynomial.C (Polynomial.C (x u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (U u v)),
        innerX (A u v) * Polynomial.C (Polynomial.C (V u v)) - outerY (A u v) * Polynomial.C (Polynomial.C (y u v))}) ≤ _
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro p hp
    let E := Polynomial.Bivariate.equivMvPolynomial (A u v)
    have he : (ambientAugmentation u v).comp E.toAlgHom =
        (Polynomial.aevalAeval 0 0 : (A u v)[X][Y] →ₐ[A u v] A u v) := by
      apply (Polynomial.aevalAevalEquiv (A u v) (A u v)).symm.injective
      apply Prod.ext
      · change ambientAugmentation u v (E (Polynomial.C Polynomial.X)) =
          Polynomial.aevalAeval 0 0 (Polynomial.C (Polynomial.X : Polynomial (A u v)))
        rw [show E (Polynomial.C Polynomial.X) = MvPolynomial.X 0 from
          Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.aevalAeval_X]
        exact MvPolynomial.aeval_X _ _
      · change ambientAugmentation u v (E (Polynomial.X : (A u v)[X][Y])) =
          Polynomial.aevalAeval 0 0 (Polynomial.X : (A u v)[X][Y])
        rw [show E (Polynomial.X : (A u v)[X][Y]) = MvPolynomial.X 1 from
          Polynomial.Bivariate.equivMvPolynomial_X, Polynomial.aevalAeval_Y]
        exact MvPolynomial.aeval_X _ _
    have h (a b : A u v) : ambientAugmentation u v
        (E (innerX (A u v) * Polynomial.C (Polynomial.C a) - outerY (A u v) * Polynomial.C (Polynomial.C b))) = 0 := by
      change ((ambientAugmentation u v).comp E.toAlgHom)
        (innerX (A u v) * Polynomial.C (Polynomial.C a) - outerY (A u v) * Polynomial.C (Polynomial.C b)) = 0
      rw [he]
      simp only [map_sub, map_mul, innerX, outerY, Polynomial.aevalAeval_Y, Polynomial.aevalAeval_C,
        Polynomial.aeval_X, zero_mul, sub_self]
    change ambientAugmentation u v (E p) = 0
    rcases hp with hp | hp
    · rw [hp]
      exact h (x u v) (U u v)
    · rw [Set.mem_singleton_iff] at hp
      rw [hp]
      exact h (V u v) (y u v))

/-- The original nodal ring is exactly the degree-zero part of the graded incidence algebra. -/
theorem gradedIncidence_degreeZero_bijective :
    Function.Bijective (algebraMap (A u v) (gradedIncidenceGrading u v 0)) := by
  constructor
  · intro a b h
    have h' := congrArg (fun z : gradedIncidenceGrading u v 0 => incidenceAugmentation u v z.val) h
    change incidenceAugmentation u v (algebraMap (A u v) (GradedIncidenceAlgebra u v) a) =
      incidenceAugmentation u v (algebraMap (A u v) (GradedIncidenceAlgebra u v) b) at h'
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h'
  · intro a
    rcases a.property with ⟨p, hp, ha⟩
    have hp0 : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hp
    have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp0
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    change Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.C (p.coeff 0)) = a.val
    exact (congrArg (Ideal.Quotient.mk (gradedIncidenceIdeal u v)) hpC.symm).trans ha

/-- The genuine projective scheme of the marked-node incidence presentation. -/
def markedNodeIncidenceProj : Scheme := Proj (gradedIncidenceGrading u v)

/-- Its projective structure morphism lands on the actual original marked nodal chart. -/
def markedNodeIncidenceProj_toOriginal : markedNodeIncidenceProj u v ⟶ Spec (CommRingCat.of (A u v)) :=
  Proj.toSpecZero (gradedIncidenceGrading u v) ≫
    (Scheme.Spec.mapIso (RingEquiv.ofBijective (algebraMap (A u v) (gradedIncidenceGrading u v 0))
      (gradedIncidence_degreeZero_bijective u v)).toCommRingCatIso.op).hom

private abbrev projectiveVariable (i : Fin 2) : GradedIncidenceAlgebra u v :=
  Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)

/-- The actual degree-zero homogeneous localization of a standard projective chart. -/
abbrev IncidenceProjChartRing (i : Fin 2) :=
  HomogeneousLocalization.Away (gradedIncidenceGrading u v) (projectiveVariable u v i)

private theorem positive_ambient_mem_variables (n : ℕ) (hn : n ≠ 0) (p : GradedIncidenceAmbient u v)
    (hp : p.IsHomogeneous n) : p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 2 → GradedIncidenceAmbient u v)) := by
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hd : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  simp only [hm0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hd
  exact hn hd.symm

private theorem irrelevant_le_projectiveVariables :
    (HomogeneousIdeal.irrelevant (gradedIncidenceGrading u v)).toIdeal ≤
      Ideal.span (Set.range (projectiveVariable u v)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  obtain ⟨p, hp, hpa⟩ := ha
  change Ideal.Quotient.mk (gradedIncidenceIdeal u v) p = a at hpa
  subst a
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (gradedIncidenceIdeal u v))
    (positive_ambient_mem_variables u v n (Nat.ne_of_gt hn) p hp)
  change Ideal.Quotient.mk (gradedIncidenceIdeal u v) p ∈ Ideal.span
    (Set.range (fun i : Fin 2 => Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)))
  simpa only [Ideal.map_span, ← Set.range_comp, Function.comp_def] using h

/-- The original two homogeneous incidence coordinates define the two standard opens. -/
def markedNodeIncidenceProj_open (i : Fin 2) : (markedNodeIncidenceProj u v).Opens :=
  Proj.basicOpen (gradedIncidenceGrading u v) (projectiveVariable u v i)

/-- The two original degree-one incidence charts cover the whole projective scheme. -/
theorem markedNodeIncidenceProj_cover : (⨆ i : Fin 2, markedNodeIncidenceProj_open u v i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (gradedIncidenceGrading u v) (projectiveVariable u v) (irrelevant_le_projectiveVariables u v)

private abbrev ambientGrading := MvPolynomial.homogeneousSubmodule (Fin 2) (A u v)

local instance projectiveIncidenceAmbientGrading : GradedAlgebra (ambientGrading u v) :=
  MvPolynomial.gradedAlgebra

private def quotientGraded : ambientGrading u v →+*ᵍ gradedIncidenceGrading u v where
  __ := Ideal.Quotient.mk (gradedIncidenceIdeal u v)
  map_mem {_i} {a} ha := ⟨a, ha, rfl⟩

private theorem quotientGraded_surjective : Function.Surjective (quotientGraded u v) :=
  Ideal.Quotient.mk_surjective

/-- The actual projective incidence scheme maps into the projective line over the original node. -/
def markedNodeIncidenceProj_embedding : markedNodeIncidenceProj u v ⟶ Proj (ambientGrading u v) :=
  Proj.map (quotientGraded u v) (WP.Geometry.SurjectiveGradedProj.relevant _ (quotientGraded_surjective u v))

/-- The original homogeneous incidence equations cut out a closed immersion. -/
theorem markedNodeIncidenceProj_embedding_isClosedImmersion : IsClosedImmersion (markedNodeIncidenceProj_embedding u v) :=
  WP.Geometry.SurjectiveGradedProj.map_isClosedImmersion _ (quotientGraded_surjective u v)

/-- The embedding's range is the actual vanishing locus of the marked-node incidence equations. -/
theorem markedNodeIncidenceProj_embedding_range :
    Set.range (markedNodeIncidenceProj_embedding u v) =
      ProjectiveSpectrum.zeroLocus (ambientGrading u v) (gradedIncidenceIdeal u v) := by
  change Set.range (ProjectiveSpectrum.comap (quotientGraded u v)
    (WP.Geometry.SurjectiveGradedProj.relevant _ (quotientGraded_surjective u v))) = _
  rw [WP.Geometry.SurjectiveGradedProj.range_comap _ (quotientGraded_surjective u v)]
  congr 1
  ext a
  exact Ideal.Quotient.eq_zero_iff_mem

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
