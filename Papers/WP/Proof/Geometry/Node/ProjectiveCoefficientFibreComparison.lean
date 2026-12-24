import Papers.WP.Proof.Geometry.Node.GeneralFieldZChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Coefficient extension of the unchanged projective family, followed by its
canonical comparison on literal categorical fibres. The parameter stays T. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFibreGlobal
open Polynomial MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveSmoothing
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

abbrev coefficientMap : Polynomial K →+* Polynomial L :=
  Polynomial.mapRingHom (GeneralFieldFibre.groundMap K L ρ)

def ambientMap : ProjectiveSmoothing.Ambient K →+* ProjectiveSmoothing.Ambient L :=
  MvPolynomial.map (coefficientMap K L ρ)

theorem ambientMap_equation : ambientMap K L ρ (ProjectiveSmoothing.equation K) =
    ProjectiveSmoothing.equation L := by
  simp [ambientMap, ProjectiveSmoothing.equation]

def quotientMap : ProjectiveSmoothing.CoordinateRing K →+*
    ProjectiveSmoothing.CoordinateRing L :=
  Ideal.Quotient.lift (ProjectiveSmoothing.equationIdeal K)
    ((Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal L)).comp (ambientMap K L ρ)) (by
      change ProjectiveSmoothing.equationIdeal K ≤ RingHom.ker
        ((Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal L)).comp (ambientMap K L ρ))
      rw [ProjectiveSmoothing.equationIdeal, Ideal.span_le]
      rintro p (rfl : p = ProjectiveSmoothing.equation K)
      change Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal L)
        (ambientMap K L ρ (ProjectiveSmoothing.equation K)) = 0
      rw [ambientMap_equation]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

@[simp] theorem quotientMap_variable (i : Fin 3) :
    quotientMap K L ρ (ProjectiveSmoothing.variableClass K i) =
      ProjectiveSmoothing.variableClass L i := by
  change Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal L)
    (ambientMap K L ρ (MvPolynomial.X i)) = _
  simp [ambientMap, ProjectiveSmoothing.variableClass]

theorem quotientMap_ground (p : Polynomial K) :
    quotientMap K L ρ (algebraMap (Polynomial K) (ProjectiveSmoothing.CoordinateRing K) p) =
      algebraMap (Polynomial L) (ProjectiveSmoothing.CoordinateRing L) (coefficientMap K L ρ p) := by
  change Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal L)
    (ambientMap K L ρ (MvPolynomial.C p)) = _
  simp only [ambientMap, MvPolynomial.map_C]
  rfl

def gradedMap : ProjectiveSmoothing.grading K →+*ᵍ ProjectiveSmoothing.grading L where
  __ := quotientMap K L ρ
  map_mem {_n} {_a} ha := by
    obtain ⟨p, hp, hpa⟩ := ha
    change Ideal.Quotient.mk (ProjectiveSmoothing.equationIdeal K) p = _ at hpa
    subst hpa
    exact ⟨ambientMap K L ρ p, hp.map (coefficientMap K L ρ), rfl⟩

theorem relevant : HomogeneousIdeal.irrelevant (ProjectiveSmoothing.grading L) ≤
    (HomogeneousIdeal.irrelevant (ProjectiveSmoothing.grading K)).map (gradedMap K L ρ) := by
  apply (ProjectiveSmoothing.irrelevant_le_variables L).trans
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [← quotientMap_variable K L ρ i]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide)
    (ProjectiveSmoothing.variableClass_degree_one K i)

def totalMap : ProjectiveSmoothing.totalScheme L ⟶ ProjectiveSmoothing.totalScheme K :=
  Proj.map (gradedMap K L ρ) (relevant K L ρ)

def chartMap (i : Fin 3) : ProjectiveZeroFiber.FamilyChartRing K i →+*
    ProjectiveZeroFiber.FamilyChartRing L i :=
  HomogeneousLocalization.map (gradedMap K L ρ) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    change ProjectiveSmoothing.variableClass L i ^ n =
      gradedMap K L ρ (ProjectiveSmoothing.variableClass K i ^ n)
    rw [map_pow]
    exact congrArg (fun a => a ^ n) (quotientMap_variable K L ρ i).symm)

@[reassoc] theorem chartMap_square (i : Fin 3) :
    Proj.awayι (ProjectiveSmoothing.grading L) (ProjectiveSmoothing.variableClass L i)
      (ProjectiveSmoothing.variableClass_degree_one L i) Nat.zero_lt_one ≫ totalMap K L ρ =
    Spec.map (CommRingCat.ofHom (chartMap K L ρ i)) ≫
      Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
        (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one := by
  have h := Proj.awayι_comp_map (gradedMap K L ρ) (relevant K L ρ)
    Nat.zero_lt_one (ProjectiveSmoothing.variableClass K i)
      (ProjectiveSmoothing.variableClass_degree_one K i)
  have natural (t : ProjectiveSmoothing.CoordinateRing L)
      (ht : gradedMap K L ρ (ProjectiveSmoothing.variableClass K i) = t) :
      Proj.awayι (ProjectiveSmoothing.grading L) t
        (ht ▸ (gradedMap K L ρ).map_mem (ProjectiveSmoothing.variableClass_degree_one K i))
          Nat.zero_lt_one ≫ totalMap K L ρ =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (gradedMap K L ρ)
        (P := Submonoid.powers (ProjectiveSmoothing.variableClass K i))
        (Q := Submonoid.powers t) (by
          rintro a ⟨n, rfl⟩
          refine ⟨n, ?_⟩
          rw [map_pow, ht]))) ≫
        Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i)
          (ProjectiveSmoothing.variableClass_degree_one K i) Nat.zero_lt_one := by
    subst t
    exact h
  exact natural _ (quotientMap_variable K L ρ i)

theorem chartMap_ground (i : Fin 3) (p : Polynomial K) :
    chartMap K L ρ i (ProjectiveZeroFiber.familyChartGround K i p) =
      ProjectiveZeroFiber.familyChartGround L i (coefficientMap K L ρ p) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk
    (quotientMap K L ρ (algebraMap (Polynomial K) (ProjectiveSmoothing.CoordinateRing K) p))
    ⟨quotientMap K L ρ (ProjectiveSmoothing.variableClass K i ^ 0), _⟩ =
    Localization.mk (algebraMap (Polynomial L) (ProjectiveSmoothing.CoordinateRing L)
      (coefficientMap K L ρ p)) ⟨ProjectiveSmoothing.variableClass L i ^ 0, _⟩
  simp only [quotientMap_ground, pow_zero, map_one]

@[reassoc] theorem totalMap_base : totalMap K L ρ ≫ ProjectiveSmoothing.structureMorphism K =
    ProjectiveSmoothing.structureMorphism L ≫ Spec.map (CommRingCat.ofHom (coefficientMap K L ρ)) := by
  let U := Proj.affineOpenCoverOfIrrelevantLESpan (ProjectiveSmoothing.grading L)
    (ProjectiveSmoothing.variableClass L) (fun i => ProjectiveSmoothing.variableClass_degree_one L i)
      (fun _ => Nat.zero_lt_one) (ProjectiveSmoothing.irrelevant_le_variables L)
  apply U.openCover.hom_ext
  intro i
  change Fin 3 at i
  change Proj.awayι (ProjectiveSmoothing.grading L) (ProjectiveSmoothing.variableClass L i)
    (ProjectiveSmoothing.variableClass_degree_one L i) Nat.zero_lt_one ≫
      totalMap K L ρ ≫ ProjectiveSmoothing.structureMorphism K =
    Proj.awayι (ProjectiveSmoothing.grading L) (ProjectiveSmoothing.variableClass L i)
      (ProjectiveSmoothing.variableClass_degree_one L i) Nat.zero_lt_one ≫
        ProjectiveSmoothing.structureMorphism L ≫ _
  rw [chartMap_square_assoc, ProjectiveZeroFiber.familyAway_base, ← Category.assoc,
    ProjectiveZeroFiber.familyAway_base, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact chartMap_ground K L ρ i

@[reassoc] theorem totalMap_ground : totalMap K L ρ ≫ ProjectiveSmoothing.groundMorphism K =
    ProjectiveSmoothing.groundMorphism L ≫
      Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [ProjectiveSmoothing.groundMorphism, totalMap_base_assoc,
    ProjectiveSmoothing.groundMorphism, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact Polynomial.map_C _

theorem totalMap_preimage (i : Fin 3) : totalMap K L ρ ⁻¹ᵁ ProjectiveSmoothing.standardChart K i =
    ProjectiveSmoothing.standardChart L i := by
  change Proj.map (gradedMap K L ρ) (relevant K L ρ) ⁻¹ᵁ
    Proj.basicOpen (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K i) = _
  rw [Proj.map_preimage_basicOpen]
  change Proj.basicOpen _ (quotientMap K L ρ (ProjectiveSmoothing.variableClass K i)) = _
  rw [quotientMap_variable]
  rfl

abbrev scalarEvaluation : Polynomial L →+* L :=
  (Polynomial.aeval (GeneralFieldFibre.scalarValue K L ρ)).toRingHom

theorem evaluation_coefficient : (scalarEvaluation K L ρ).comp (coefficientMap K L ρ) = ρ := by
  apply (show (scalarEvaluation K L ρ).comp (coefficientMap K L ρ) =
    Polynomial.eval₂RingHom (GeneralFieldFibre.groundMap K L ρ)
      (GeneralFieldFibre.scalarValue K L ρ) from ?_).trans
        (GeneralFieldFibre.rho_eq_eval K L ρ).symm
  apply Polynomial.ringHom_ext'
  · ext a
    simp [scalarEvaluation, coefficientMap]
  · simp [scalarEvaluation]

@[reassoc] theorem point_square :
    ProjectiveScalarFibre.scalarPoint L (GeneralFieldFibre.scalarValue K L ρ) ≫
      Spec.map (CommRingCat.ofHom (coefficientMap K L ρ)) = GeneralFieldFibre.fieldPoint K L ρ := by
  rw [ProjectiveScalarFibre.scalarPoint, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (evaluation_coefficient K L ρ)

def comparison : ProjectiveScalarFibre.Fibre L (GeneralFieldFibre.scalarValue K L ρ) ⟶
    GeneralFieldFibre.Fibre K L ρ :=
  pullback.lift (ProjectiveScalarFibre.toTotal L _ ≫ totalMap K L ρ)
    (ProjectiveScalarFibre.structureMorphism L _) (by
      rw [Category.assoc, totalMap_base, ProjectiveScalarFibre.base_square_assoc, point_square])

@[reassoc] theorem comparison_total : comparison K L ρ ≫ GeneralFieldFibre.toTotal K L ρ =
    ProjectiveScalarFibre.toTotal L _ ≫ totalMap K L ρ := pullback.lift_fst _ _ _
@[reassoc] theorem comparison_ground : comparison K L ρ ≫ GeneralFieldFibre.structureMorphism K L ρ =
    ProjectiveScalarFibre.structureMorphism L _ := pullback.lift_snd _ _ _
@[reassoc] theorem comparison_K : comparison K L ρ ≫ GeneralFieldFibre.toTotal K L ρ ≫
    ProjectiveSmoothing.groundMorphism K = ProjectiveScalarFibre.structureMorphism L _ ≫
      Spec.map (CommRingCat.ofHom (GeneralFieldFibre.groundMap K L ρ)) := by
  rw [GeneralFieldFibre.ground_square, comparison_ground_assoc]

theorem comparison_preimage (i : Fin 3) : comparison K L ρ ⁻¹ᵁ GeneralFieldFibre.chartOpen K L ρ i =
    GeneralFieldFibre.chartOpen L L (scalarEvaluation K L ρ) i := by
  rw [GeneralFieldFibre.chartOpen, ← Scheme.Hom.comp_preimage, comparison_total,
    Scheme.Hom.comp_preimage, totalMap_preimage]
  rfl

end WP.Geometry.GeneralFibreGlobal
