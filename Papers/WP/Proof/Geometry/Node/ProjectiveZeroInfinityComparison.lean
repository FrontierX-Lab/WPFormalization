import Papers.WP.Proof.Geometry.Node.ProjectiveZeroInfinityAlgebra
import Papers.WP.Proof.Geometry.Node.ProjectiveInfinityZeroBaseChange
import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingGlobalFlat
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroZComparison

/-! Actual X/Y open squares for the fixed projective specialization and
its canonical comparison with the literal categorical zero fibre. -/
noncomputable section
namespace WP.Geometry.ProjectiveZeroFiber
open Polynomial AlgebraicGeometry HomogeneousLocalization CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveNode
open scoped WP.Geometry.ProjectiveZeroInfinity WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [CommRing K] (b : Bool)

def familyInfinityEquiv : FamilyChartRing K (activeIndex b) ≃+* Polynomial (Polynomial K) := by
  cases b
  · exact (ProjectiveSmoothing.xChartPolynomialEquiv K).toRingEquiv
  · exact (ProjectiveSmoothing.yChartPolynomialEquiv K).toRingEquiv

theorem familyInfinityEquiv_ground (p : Polynomial K) :
    familyInfinityEquiv K b (familyChartGround K (activeIndex b) p) = C p := by
  cases b
  · exact (ProjectiveSmoothing.xChartPolynomialEquiv K).commutes p
  · exact (ProjectiveSmoothing.yChartPolynomialEquiv K).commutes p

def familyInfinityCoordinate (i : Fin 3) : FamilyChartRing K (activeIndex b) :=
  Away.mk (ProjectiveSmoothing.grading K)
    (ProjectiveSmoothing.variableClass_degree_one K (activeIndex b)) 1
      (ProjectiveSmoothing.variableClass K i)
        (by simpa using ProjectiveSmoothing.variableClass_degree_one K i)

theorem familyInfinityEquiv_z :
    familyInfinityEquiv K b (familyInfinityCoordinate K b 2) = X := by
  cases b
  · exact ProjectiveSmoothing.xChartToPolynomial_coordinate K 2
  · exact ProjectiveSmoothing.yChartPolynomialEquiv_coordinate K 2

theorem infinitySpecialization_coordinate (i : Fin 3) :
    chartSpecialization K (activeIndex b) (familyInfinityCoordinate K b i) =
      ProjectiveZeroInfinity.coordinate K b i := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (specialization K (ProjectiveSmoothing.variableClass K i))
    ⟨specialization K (ProjectiveSmoothing.variableClass K (activeIndex b) ^ 1), _⟩ = _
  simp only [map_pow, specialization_variable]
  rfl

theorem infinitySpecialization_polynomial :
    (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingHom.comp
      (chartSpecialization K (activeIndex b)) =
    (ProjectiveInfinityZero.evaluation K).comp (familyInfinityEquiv K b).toRingHom := by
  let h := ((ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingHom.comp
    (chartSpecialization K (activeIndex b))).comp (familyInfinityEquiv K b).symm.toRingHom
  have hh : h = ProjectiveInfinityZero.evaluation K := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro p
      have hc : (familyInfinityEquiv K b).symm (C p) =
          familyChartGround K (activeIndex b) p := by
        apply (familyInfinityEquiv K b).injective
        rw [RingEquiv.apply_symm_apply, familyInfinityEquiv_ground]
      change ProjectiveZeroInfinity.chartPolynomialEquiv K b
        (chartSpecialization K (activeIndex b) ((familyInfinityEquiv K b).symm (C p))) = _
      rw [hc, chartSpecialization_ground]
      change ProjectiveZeroInfinity.chartPolynomialEquiv K b
        (algebraMap K _ (NodeAlgebra.atOrigin K p)) =
          Polynomial.map (NodeAlgebra.atOrigin K) (C p)
      rw [Polynomial.map_C]
      exact (ProjectiveZeroInfinity.chartPolynomialEquiv K b).commutes _
    · have hz : (familyInfinityEquiv K b).symm X = familyInfinityCoordinate K b 2 := by
        apply (familyInfinityEquiv K b).injective
        rw [RingEquiv.apply_symm_apply, familyInfinityEquiv_z]
      change ProjectiveZeroInfinity.chartPolynomialEquiv K b
        (chartSpecialization K (activeIndex b) ((familyInfinityEquiv K b).symm X)) = _
      rw [hz, infinitySpecialization_coordinate]
      change ProjectiveZeroInfinity.chartToPolynomial K b
        (ProjectiveZeroInfinity.coordinate K b 2) = Polynomial.map (NodeAlgebra.atOrigin K).toRingHom X
      rw [Polynomial.map_X]
      exact ProjectiveZeroInfinity.chartToPolynomial_coordinate K b 2
  apply RingHom.ext
  intro a
  have ha := RingHom.congr_fun hh (familyInfinityEquiv K b a)
  simpa only [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] using ha

def familyInfinityOpen : (ProjectiveSmoothing.totalScheme K).Opens :=
  ProjectiveSmoothing.standardChart K (activeIndex b)

def familyInfinityEmbedding : Spec (CommRingCat.of (Polynomial (Polynomial K))) ⟶
    ProjectiveSmoothing.totalScheme K :=
  Spec.map (CommRingCat.ofHom (familyInfinityEquiv K b).toRingHom) ≫
    Proj.awayι (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K (activeIndex b))
      (ProjectiveSmoothing.variableClass_degree_one K (activeIndex b)) Nat.zero_lt_one

scoped instance familyInfinityEmbedding_open : IsOpenImmersion (familyInfinityEmbedding K b) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (familyInfinityEquiv K b).toRingHom)) := by
    change IsIso (Scheme.Spec.mapIso (familyInfinityEquiv K b).symm.toCommRingCatIso.op).inv
    infer_instance
  dsimp only [familyInfinityEmbedding]
  infer_instance

@[reassoc] theorem familyInfinityEmbedding_base : familyInfinityEmbedding K b ≫
    ProjectiveSmoothing.structureMorphism K = ProjectiveInfinityZero.polynomialBase K := by
  rw [familyInfinityEmbedding, Category.assoc, familyAway_base, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact familyInfinityEquiv_ground K b p

def specialInfinityEmbedding : Spec (CommRingCat.of (Polynomial K)) ⟶ ProjectiveNode.conic K :=
  Spec.map (CommRingCat.ofHom (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingHom) ≫
    Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K (activeIndex b))
      (ProjectiveNode.variableClass_degree_one K (activeIndex b)) Nat.zero_lt_one

scoped instance specialInfinityEmbedding_open : IsOpenImmersion (specialInfinityEmbedding K b) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingHom)) := by
    change IsIso (Scheme.Spec.mapIso (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingEquiv.symm.toCommRingCatIso.op).inv
    infer_instance
  dsimp only [specialInfinityEmbedding]
  infer_instance
open scoped WP.Geometry.ProjectiveZeroFiber

@[reassoc] theorem specialInfinityEmbedding_base : specialInfinityEmbedding K b ≫
    ProjectiveNode.structureMorphism K = ProjectiveInfinityZero.polynomialGround K := by
  rw [specialInfinityEmbedding, Category.assoc, specialAway_base, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (ProjectiveZeroInfinity.chartPolynomialEquiv K b).commutes c

@[reassoc] theorem specialization_on_infinityChart : specialInfinityEmbedding K b ≫
    specializationMorphism K = ProjectiveInfinityZero.evaluationMorphism K ≫
      familyInfinityEmbedding K b := by
  rw [specialInfinityEmbedding, Category.assoc, chartSpecialization_square,
    familyInfinityEmbedding, ProjectiveInfinityZero.evaluationMorphism,
    ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (infinitySpecialization_polynomial K b)

def infinityIntoFiber : Spec (CommRingCat.of (Polynomial K)) ⟶ ZeroFiber K :=
  specialInfinityEmbedding K b ≫ comparison K

@[reassoc] theorem infinityIntoFiber_fst : infinityIntoFiber K b ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
      ProjectiveInfinityZero.evaluationMorphism K ≫ familyInfinityEmbedding K b := by
  rw [infinityIntoFiber, Category.assoc, comparison_fst, specialization_on_infinityChart]

@[reassoc] theorem infinityIntoFiber_snd : infinityIntoFiber K b ≫
    pullback.snd (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
      ProjectiveInfinityZero.polynomialGround K := by
  rw [infinityIntoFiber, Category.assoc, comparison_snd, specialInfinityEmbedding_base]

theorem infinityFiberChart_isPullback :
    IsPullback (ProjectiveInfinityZero.evaluationMorphism K) (infinityIntoFiber K b)
      (familyInfinityEmbedding K b)
        (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K)) := by
  apply (IsPullback.paste_vert_iff (IsPullback.of_hasPullback
    (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (infinityIntoFiber_fst K b).symm).mp
  rw [infinityIntoFiber_snd, familyInfinityEmbedding_base]
  exact ProjectiveInfinityZero.polynomialZero_isPullback K

abbrev FiberInfinityChart := pullback
  (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K)) (familyInfinityEmbedding K b)

def fiberInfinityPolynomialIso : FiberInfinityChart K b ≅ Spec (CommRingCat.of (Polynomial K)) :=
  (infinityFiberChart_isPullback K b).flip.isoPullback.symm

@[reassoc] theorem fiberInfinityPolynomialIso_inv_fst : (fiberInfinityPolynomialIso K b).inv ≫
    pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyInfinityEmbedding K b) = infinityIntoFiber K b :=
  (infinityFiberChart_isPullback K b).flip.isoPullback_hom_fst

@[reassoc] theorem fiberInfinityPolynomialIso_inv_snd : (fiberInfinityPolynomialIso K b).inv ≫
    pullback.snd (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyInfinityEmbedding K b) = ProjectiveInfinityZero.evaluationMorphism K :=
  (infinityFiberChart_isPullback K b).flip.isoPullback_hom_snd

@[reassoc] theorem fiberInfinityPolynomialIso_inv_ground : (fiberInfinityPolynomialIso K b).inv ≫
    pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyInfinityEmbedding K b) ≫
        pullback.snd (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
          ProjectiveInfinityZero.polynomialGround K := by
  rw [fiberInfinityPolynomialIso_inv_fst_assoc, infinityIntoFiber_snd]

def fiberInfinityOpen : (ZeroFiber K).Opens :=
  pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) ⁻¹ᵁ familyInfinityOpen K b

theorem familyInfinityEmbedding_range : (familyInfinityEmbedding K b).opensRange =
    familyInfinityOpen K b := by
  have : IsIso (Spec.map (CommRingCat.ofHom (familyInfinityEquiv K b).toRingHom)) := by
    change IsIso (Scheme.Spec.mapIso (familyInfinityEquiv K b).symm.toCommRingCatIso.op).inv
    infer_instance
  dsimp only [familyInfinityEmbedding]
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  change (((Proj.basicOpenIsoSpec _ _ _ _).inv ≫ _).opensRange) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  rfl

theorem specialInfinityEmbedding_range : (specialInfinityEmbedding K b).opensRange =
    ProjectiveZeroInfinity.chart K b := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingHom)) := by
    change IsIso (Scheme.Spec.mapIso
      (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingEquiv.symm.toCommRingCatIso.op).inv
    infer_instance
  dsimp only [specialInfinityEmbedding]
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  change (((Proj.basicOpenIsoSpec _ _ _ _).inv ≫ _).opensRange) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  rfl

theorem fiberInfinityChart_range :
    (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyInfinityEmbedding K b)).opensRange = fiberInfinityOpen K b := by
  rw [Scheme.Hom.opensRange_pullbackFst, familyInfinityEmbedding_range]
  rfl

theorem comparison_preimage_infinity : comparison K ⁻¹ᵁ fiberInfinityOpen K b =
    ProjectiveZeroInfinity.chart K b := by
  rw [fiberInfinityOpen, ← Scheme.Hom.comp_preimage, comparison_fst]
  change Proj.map (specializationGraded K) (specialization_relevant K) ⁻¹ᵁ
    Proj.basicOpen (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K (activeIndex b)) = _
  rw [Proj.map_preimage_basicOpen]
  change Proj.basicOpen (ProjectiveNode.grading K)
    (specialization K (ProjectiveSmoothing.variableClass K (activeIndex b))) = _
  rw [specialization_variable]
  rfl

theorem comparisonInfinity_isPullback : IsPullback (specialInfinityEmbedding K b)
    (fiberInfinityPolynomialIso K b).inv (comparison K)
    (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyInfinityEmbedding K b)) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _
    (by rw [fiberInfinityPolynomialIso_inv_fst]; rfl)
  rw [fiberInfinityChart_range, comparison_preimage_infinity, specialInfinityEmbedding_range]

theorem comparison_restrict_infinity_isIso : IsIso (comparison K ∣_ fiberInfinityOpen K b) := by
  have hlocal : IsIso (pullback.snd (comparison K)
      (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
        (familyInfinityEmbedding K b))) := by
    rw [← (comparisonInfinity_isPullback K b).isoPullback_inv_snd]
    infer_instance
  have h : (MorphismProperty.isomorphisms Scheme)
      (comparison K ∣_ (pullback.fst
        (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
          (familyInfinityEmbedding K b)).opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictOpensRange (comparison K)
        (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
          (familyInfinityEmbedding K b)))).mpr hlocal
  rw [fiberInfinityChart_range] at h
  exact h

end WP.Geometry.ProjectiveZeroFiber
