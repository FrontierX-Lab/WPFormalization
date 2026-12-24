import Papers.WP.Proof.Geometry.Node.ProjectiveInfinityFractionAlgebra
import Papers.WP.Proof.Geometry.Node.ProjectiveGenericSource

/-! Actual equality of the polynomial generic point in the two P¹ charts.
It is proved through the genuine homogeneous overlap D(U0*U1), preserving
its original fraction field and the reciprocal infinity scalar. -/
noncomputable section
namespace WP.Geometry.ProjectiveLineInfinity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization Polynomial
open ProjectiveNodeComponents PolynomialFractionReciprocal
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

def fieldEvaluation : LineAmbient K →ₐ[K] F K :=
  MvPolynomial.aeval ![PolynomialFractionReciprocal.coordinate K, 1]

@[simp] theorem fieldEvaluation_zero : fieldEvaluation K (MvPolynomial.X 0) =
    PolynomialFractionReciprocal.coordinate K := by simp [fieldEvaluation]
@[simp] theorem fieldEvaluation_one : fieldEvaluation K (MvPolynomial.X 1) = 1 := by
  simp [fieldEvaluation]

def evaluateAway (f : LineAmbient K) (hf : fieldEvaluation K f ≠ 0) :
    HomogeneousLocalization.Away (lineGrading K) f →+* F K :=
  (Localization.awayLift (fieldEvaluation K).toRingHom f (isUnit_iff_ne_zero.mpr hf)).comp
    (algebraMap _ (Localization.Away f))

theorem evaluateAway_mk (f : LineAmbient K) (hf : fieldEvaluation K f ≠ 0)
    {d : ℕ} (hd : f ∈ lineGrading K d) (n : ℕ) (p : LineAmbient K)
    (hp : p ∈ lineGrading K (n • d)) :
    evaluateAway K f hf (Away.mk (lineGrading K) hd n p hp) =
      fieldEvaluation K p / (fieldEvaluation K f) ^ n := by
  change Localization.awayLift (fieldEvaluation K).toRingHom f (isUnit_iff_ne_zero.mpr hf)
    (Localization.mk p ⟨f ^ n, n, rfl⟩) = _
  change Localization.awayLift (fieldEvaluation K).toRingHom f (isUnit_iff_ne_zero.mpr hf)
    (Localization.mk p ⟨f ^ n, n, rfl⟩) =
      (fieldEvaluation K).toRingHom p / (fieldEvaluation K f) ^ n
  simpa only [div_eq_mul_inv, inv_pow] using
    Localization.awayLift_mk (fieldEvaluation K).toRingHom f p (fieldEvaluation K f)⁻¹
      (mul_inv_cancel₀ hf) n

def primaryEvaluation : LineChart K →+* F K :=
  evaluateAway K (MvPolynomial.X 1) (by simp)
def infinityEvaluation : Chart K →+* F K :=
  evaluateAway K (MvPolynomial.X 0) (by
    rw [fieldEvaluation_zero]
    exact (coordinate_transcendental K).ne_zero)

theorem primaryEvaluation_eq : primaryEvaluation K =
    (algebraMap K[X] (F K)).comp (lineChartEquiv K).toRingHom := by
  have he : (fieldEvaluation K).toRingHom =
      (algebraMap K[X] (F K)).comp (lineEvaluation K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [fieldEvaluation, lineEvaluation] using
        IsScalarTower.algebraMap_apply K K[X] (F K) c
    · intro i
      fin_cases i <;>
        simp [fieldEvaluation, lineEvaluation, PolynomialFractionReciprocal.coordinate]
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (lineGrading K) (lineZDegree K) a
  rw [primaryEvaluation, evaluateAway_mk, fieldEvaluation_one, one_pow, div_one]
  change fieldEvaluation K p = algebraMap K[X] (F K) (lineChartEvaluation K _)
  rw [lineChartEvaluation_mk]
  exact RingHom.congr_fun he p

theorem infinityEvaluation_eq : infinityEvaluation K = fractionEmbedding K := by
  apply (RingHom.cancel_right (f := (polynomialEquiv K).symm.toRingHom)
    (polynomialEquiv K).symm.surjective).mp
  apply Polynomial.ringHom_ext'
  · ext c
    have hc : (polynomialEquiv K).symm (C c) =
        Away.mk (lineGrading K) (degree K) 0 (MvPolynomial.C c)
          (by
            change (MvPolynomial.C c).IsHomogeneous 0
            exact MvPolynomial.isHomogeneous_C (Fin 2) c) := by
      apply (polynomialEquiv K).injective
      rw [RingEquiv.apply_symm_apply, polynomialEquiv_ground]
    change infinityEvaluation K ((polynomialEquiv K).symm (C c)) =
      reciprocal K (algebraMap K[X] (F K) (polynomialEquiv K ((polynomialEquiv K).symm (C c))))
    rw [RingEquiv.apply_symm_apply, hc, infinityEvaluation, evaluateAway_mk]
    simp only [pow_zero, div_one]
    have hec : fieldEvaluation K (MvPolynomial.C c) = algebraMap K (F K) c := by
      simp [fieldEvaluation]
    rw [hec]
    change algebraMap K (F K) c = reciprocal K (algebraMap K[X] (F K) (algebraMap K K[X] c))
    rw [← IsScalarTower.algebraMap_apply K K[X] (F K) c, AlgEquiv.commutes]
  · have hx : (polynomialEquiv K).symm X = coordinate K := by
      apply (polynomialEquiv K).injective
      rw [RingEquiv.apply_symm_apply, polynomialEquiv_coordinate]
    change infinityEvaluation K ((polynomialEquiv K).symm X) =
      fractionEmbedding K ((polynomialEquiv K).symm X)
    rw [hx, fractionEmbedding_coordinate, coordinate, infinityEvaluation, evaluateAway_mk,
      fieldEvaluation_one, fieldEvaluation_zero, pow_one, one_div]

def overlapEvaluation : Away (lineGrading K) (MvPolynomial.X 0 * MvPolynomial.X 1) →+* F K :=
  evaluateAway K _ (by
    rw [map_mul, fieldEvaluation_zero, fieldEvaluation_one, mul_one]
    exact (coordinate_transcendental K).ne_zero)

theorem overlap_primary : (overlapEvaluation K).comp
    (awayMap (lineGrading K) (degree K)
      (mul_comm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1))) = primaryEvaluation K := by
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (lineGrading K) (lineZDegree K) a
  rw [RingHom.comp_apply, awayMap_mk]
  change evaluateAway K _ _ _ = evaluateAway K _ _ _
  rw [evaluateAway_mk, evaluateAway_mk, map_mul, map_pow, map_mul,
    fieldEvaluation_zero, fieldEvaluation_one, mul_one, one_pow, div_one]
  exact mul_div_cancel_right₀ _ (pow_ne_zero n (coordinate_transcendental K).ne_zero)

theorem overlap_infinity : (overlapEvaluation K).comp
    (awayMap (lineGrading K) (lineZDegree K) rfl) = infinityEvaluation K := by
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (lineGrading K) (degree K) a
  rw [RingHom.comp_apply, awayMap_mk]
  change evaluateAway K _ _ _ = evaluateAway K _ _ _
  rw [evaluateAway_mk, evaluateAway_mk, map_mul, map_pow, map_mul,
    fieldEvaluation_zero, fieldEvaluation_one, mul_one, one_pow, mul_one]

def genericPoint : Spec (CommRingCat.of (F K)) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (F K))) ≫ lineChartEmbedding K

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem genericPoint_infinity : genericPoint K =
    Spec.map (CommRingCat.ofHom (fractionEmbedding K)) ≫
      Proj.awayι (lineGrading K) (MvPolynomial.X 0) (degree K) Nat.zero_lt_one := by
  change Spec.map (CommRingCat.ofHom (algebraMap K[X] (F K))) ≫
    (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
      Proj.awayι (lineGrading K) (MvPolynomial.X 1) (lineZDegree K) Nat.zero_lt_one) = _
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((algebraMap K[X] (F K)).comp
    (lineChartEquiv K).toRingHom)) ≫ _ = _
  rw [← primaryEvaluation_eq, ← overlap_primary, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc,
    Proj.SpecMap_awayMap_awayι]
  rw [← infinityEvaluation_eq, ← overlap_infinity, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc,
    Proj.SpecMap_awayMap_awayι]

set_option backward.isDefEq.respectTransparency false in
theorem genericPoint_flip :
    Spec.map (CommRingCat.ofHom (reciprocal K).toRingHom) ≫ genericPoint K =
      genericPoint K ≫ (ProjectiveBranchCover.flipIso K).hom := by
  have h : genericPoint K =
      Spec.map (CommRingCat.ofHom (reciprocal K).toRingHom) ≫ genericPoint K ≫
        (ProjectiveBranchCover.flipIso K).hom := by
    conv_lhs => rw [genericPoint_infinity]
    change Spec.map (CommRingCat.ofHom ((reciprocal K).toRingHom.comp
      ((algebraMap K[X] (F K)).comp (polynomialEquiv K).toRingHom))) ≫ _ = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp,
      Spec.map_comp, Category.assoc, Category.assoc]
    change Spec.map (CommRingCat.ofHom (reciprocal K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (F K))) ≫ embedding K = _
    rw [embedding_eq_alternate]
    rfl
  have hh := congrArg (fun f => f ≫ (ProjectiveBranchCover.flipIso K).hom) h
  simpa only [ProjectiveBranchCover.flipIso, Category.assoc,
    ProjectiveBranchCover.flipMorphism_twice, Category.comp_id] using hh.symm

/- The two components of the unchanged product generic source are selected
by the genuine product projections. The whole product is never a field. -/
theorem genericSource_left :
    Spec.map (CommRingCat.ofHom (RingHom.fst (F K) (F K))) ≫
      ProjectiveNormalization.genericToSource K =
      genericPoint K ≫ (coprod.inl : projectiveLine K ⟶ ProjectiveBranchCover.Source K) := by
  have hs : Spec.map (CommRingCat.ofHom (RingHom.fst (F K) (F K))) ≫
      ProjectiveNormalization.genericToBranches K =
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (F K))) ≫
        Spec.map (CommRingCat.ofHom (RingHom.fst K[X] K[X])) := by
    rw [ProjectiveNormalization.genericToBranches, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  rw [ProjectiveNormalization.genericToSource, ← Category.assoc, hs,
    ProjectiveBranchCover.branchChartEmbedding, Category.assoc, ← Category.assoc
      (Spec.map (CommRingCat.ofHom (RingHom.fst K[X] K[X]))),
    ← coprodSpec_inl, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
    coprod.inl_map]
  rfl

theorem genericSource_right :
    Spec.map (CommRingCat.ofHom (RingHom.snd (F K) (F K))) ≫
      ProjectiveNormalization.genericToSource K =
      genericPoint K ≫ (coprod.inr : projectiveLine K ⟶ ProjectiveBranchCover.Source K) := by
  have hs : Spec.map (CommRingCat.ofHom (RingHom.snd (F K) (F K))) ≫
      ProjectiveNormalization.genericToBranches K =
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (F K))) ≫
        Spec.map (CommRingCat.ofHom (RingHom.snd K[X] K[X])) := by
    rw [ProjectiveNormalization.genericToBranches, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  rw [ProjectiveNormalization.genericToSource, ← Category.assoc, hs,
    ProjectiveBranchCover.branchChartEmbedding, Category.assoc, ← Category.assoc
      (Spec.map (CommRingCat.ofHom (RingHom.snd K[X] K[X]))),
    ← coprodSpec_inr, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
    coprod.inr_map]
  rfl

theorem genericSource_left_infinity :
    Spec.map (CommRingCat.ofHom (RingHom.fst (F K) (F K))) ≫
      ProjectiveNormalization.genericToSource K =
      Spec.map (CommRingCat.ofHom (fractionEmbedding K)) ≫
        Proj.awayι (lineGrading K) (MvPolynomial.X 0) (degree K) Nat.zero_lt_one ≫
          (coprod.inl : projectiveLine K ⟶ ProjectiveBranchCover.Source K) := by
  rw [genericSource_left, genericPoint_infinity, Category.assoc]

theorem genericSource_right_infinity :
    Spec.map (CommRingCat.ofHom (RingHom.snd (F K) (F K))) ≫
      ProjectiveNormalization.genericToSource K =
      Spec.map (CommRingCat.ofHom (fractionEmbedding K)) ≫
        Proj.awayι (lineGrading K) (MvPolynomial.X 0) (degree K) Nat.zero_lt_one ≫
          (coprod.inr : projectiveLine K ⟶ ProjectiveBranchCover.Source K) := by
  rw [genericSource_right, genericPoint_infinity, Category.assoc]

open scoped WP.Geometry.ProjectiveLineInfinity

theorem complex_fractionRing : IsFractionRing (Chart ℂ) (F ℂ) := fractionRing ℂ

theorem complex_integralClosure : IsIntegralClosure (Chart ℂ) (Chart ℂ) (F ℂ) :=
  chartIsIntegralClosure ℂ

end WP.Geometry.ProjectiveLineInfinity
