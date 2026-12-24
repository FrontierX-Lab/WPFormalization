import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedBaseNaturality
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineRationalPoints

/-! Affine changes of coordinate extend to the actual original projective
line by the graded substitutions on its original homogeneous coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousIdeal HomogeneousLocalization
open WP.AlgebraicGeometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents

namespace WP.Geometry.ProjectiveLineSpecialPoints

variable (K : Type) [Field K]

private def affineVariables (a b : K) : Fin 2 → LineAmbient K :=
  ![C a * X 0 + C b * X 1,X 1]

private def affinePolynomial (a b : K) : LineAmbient K →ₐ[K] LineAmbient K :=
  MvPolynomial.aeval (affineVariables K a b)

@[simp] private theorem affinePolynomial_C (a b c : K) :
    affinePolynomial K a b (C c) = C c :=
  (affinePolynomial K a b).commutes c

@[simp] private theorem affinePolynomial_X₀ (a b : K) :
    affinePolynomial K a b (X 0) = C a * X 0 + C b * X 1 := by
  rw [affinePolynomial, MvPolynomial.aeval_X]
  rfl

@[simp] private theorem affinePolynomial_X₁ (a b : K) :
    affinePolynomial K a b (X 1) = X 1 := by
  rw [affinePolynomial, MvPolynomial.aeval_X]
  rfl

private def affineGraded (a b : K) : lineGrading K →+*ᵍ lineGrading K where
  __ := (affinePolynomial K a b).toRingHom
  map_mem := by
    intro n p hp
    have h (i : Fin 2) : (affineVariables K a b i).IsHomogeneous 1 := by
      fin_cases i
      · change (C a * X (0 : Fin 2) + C b * X (1 : Fin 2)).IsHomogeneous 1
        exact ((isHomogeneous_C _ _).mul (isHomogeneous_X K _)).add
          ((isHomogeneous_C _ _).mul (isHomogeneous_X K _))
      · exact isHomogeneous_X K _
    change (affinePolynomial K a b p).IsHomogeneous n
    exact one_mul n ▸ (show p.IsHomogeneous n from hp).aeval _ h

private theorem affinePolynomial_comp (a b c d : K) :
    (affinePolynomial K a b).comp (affinePolynomial K c d) =
      affinePolynomial K (c*a) (c*b+d) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change affinePolynomial K a b (affinePolynomial K c d (X 0)) =
      affinePolynomial K (c*a) (c*b+d) (X 0)
    simp only [affinePolynomial_X₀, affinePolynomial_X₁, affinePolynomial_C, map_add, map_mul]
    ring
  · change affinePolynomial K a b (affinePolynomial K c d (X 1)) =
      affinePolynomial K (c*a) (c*b+d) (X 1)
    simp only [affinePolynomial_X₁]

private theorem affinePolynomial_id : affinePolynomial K 1 0 = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change affinePolynomial K 1 0 (X 0) = X 0
    simp
  · exact affinePolynomial_X₁ K 1 0

private theorem affineGraded_left (a b : K) (ha : a ≠ 0) :
    (affineGraded K a⁻¹ (-(a⁻¹*b))).comp (affineGraded K a b) =
      GradedRingHom.id (lineGrading K) := by
  apply GradedRingHom.ext
  intro p
  change (affinePolynomial K a⁻¹ (-(a⁻¹*b))).comp (affinePolynomial K a b) p = p
  rw [affinePolynomial_comp, mul_inv_cancel₀ ha, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha,
    one_mul, neg_add_cancel, affinePolynomial_id]
  rfl

private theorem affineGraded_right (a b : K) (ha : a ≠ 0) :
    (affineGraded K a b).comp (affineGraded K a⁻¹ (-(a⁻¹*b))) =
      GradedRingHom.id (lineGrading K) := by
  apply GradedRingHom.ext
  intro p
  change (affinePolynomial K a b).comp (affinePolynomial K a⁻¹ (-(a⁻¹*b))) p = p
  rw [affinePolynomial_comp, inv_mul_cancel₀ ha, add_neg_cancel, affinePolynomial_id]
  rfl

private theorem affineGraded_relevant (a b : K) (ha : a ≠ 0) :
    HomogeneousIdeal.irrelevant (lineGrading K) ≤
      (HomogeneousIdeal.irrelevant (lineGrading K)).map (affineGraded K a b) :=
  SplitGradedProj.relevant (affineGraded K a b) (affineGraded K a⁻¹ (-(a⁻¹*b)))
    (fun p => congrArg (fun f : lineGrading K →+*ᵍ lineGrading K => f p)
      (affineGraded_right K a b ha))

/-- The exact geometric map of the original projective line. -/
def lineAffineMorphism (a b : K) (ha : a ≠ 0) : projectiveLine K ⟶ projectiveLine K :=
  Proj.map (affineGraded K a b) (affineGraded_relevant K a b ha)

private theorem lineAffineMorphism_comp_inverse (a b : K) (ha : a ≠ 0) :
    lineAffineMorphism K a b ha ≫ lineAffineMorphism K a⁻¹ (-(a⁻¹*b)) (inv_ne_zero ha) =
      𝟙 (projectiveLine K) := by
  rw [lineAffineMorphism, lineAffineMorphism, ← Proj.map_comp]
  simpa only [affineGraded_right K a b ha] using (Proj.map_id (𝒜 := lineGrading K))

private theorem lineAffineMorphism_inverse_comp (a b : K) (ha : a ≠ 0) :
    lineAffineMorphism K a⁻¹ (-(a⁻¹*b)) (inv_ne_zero ha) ≫ lineAffineMorphism K a b ha =
      𝟙 (projectiveLine K) := by
  rw [lineAffineMorphism, lineAffineMorphism, ← Proj.map_comp]
  simpa only [affineGraded_left K a b ha] using (Proj.map_id (𝒜 := lineGrading K))

def lineAffineIso (a b : K) (ha : a ≠ 0) : projectiveLine K ≅ projectiveLine K :=
  ⟨lineAffineMorphism K a b ha,
    lineAffineMorphism K a⁻¹ (-(a⁻¹*b)) (inv_ne_zero ha),
    lineAffineMorphism_comp_inverse K a b ha, lineAffineMorphism_inverse_comp K a b ha⟩

theorem lineAffineMorphism_ground (a b : K) (ha : a ≠ 0) :
    lineAffineMorphism K a b ha ≫ lineStructureMorphism K = lineStructureMorphism K := by
  rw [lineStructureMorphism, lineAffineMorphism, ← Category.assoc, proj_map_toSpecZero,
    Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (lineGrading K) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  change affinePolynomial K a b (algebraMap K (LineAmbient K) c) =
    algebraMap K (LineAmbient K) c
  exact (affinePolynomial K a b).commutes c

@[simp] private theorem affineGraded_X₁ (a b : K) :
    affineGraded K a b (X 1) = X 1 :=
  affinePolynomial_X₁ K a b

private def affineLineChart (a b : K) : LineChart K →+* LineChart K :=
  HomogeneousLocalization.map (affineGraded K a b) (by
    rintro x ⟨n,rfl⟩
    exact ⟨n, by rw [map_pow, affineGraded_X₁]⟩)

private theorem affineLineChart_mk (a b : K) (n : ℕ) (p : LineAmbient K)
    (hp : p ∈ lineGrading K (n • (1 : ℕ))) :
    affineLineChart K a b (Away.mk (lineGrading K) (lineZDegree K) n p hp) =
      Away.mk (lineGrading K) (lineZDegree K) n (affineGraded K a b p)
        ((affineGraded K a b).map_mem hp) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (affineGraded K a b p)
    ⟨affineGraded K a b (X 1 ^ n), _⟩ = _
  simp only [map_pow, affineGraded_X₁, Away.val_mk]

private def affinePolynomialChart (a b : K) : Polynomial K →ₐ[K] Polynomial K :=
  Polynomial.aeval (Polynomial.C a * Polynomial.X + Polynomial.C b)

private theorem affinePolynomial_chart_evaluation (a b : K) :
    (lineEvaluation K).comp (affinePolynomial K a b) =
      (affinePolynomialChart K a b).comp (lineEvaluation K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change lineEvaluation K (affinePolynomial K a b (X 0)) =
      affinePolynomialChart K a b (lineEvaluation K (X 0))
    simp [affinePolynomialChart,lineEvaluation]
  · change lineEvaluation K (affinePolynomial K a b (X 1)) =
      affinePolynomialChart K a b (lineEvaluation K (X 1))
    simp [lineEvaluation]

private theorem affineLineChart_evaluation (a b : K) :
    (lineChartEquiv K).toRingHom.comp (affineLineChart K a b) =
      (affinePolynomialChart K a b).toRingHom.comp (lineChartEquiv K).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (lineGrading K) (lineZDegree K) x
  change lineChartEvaluation K (affineLineChart K a b (Away.mk _ _ n p hp)) =
    affinePolynomialChart K a b (lineChartEvaluation K (Away.mk _ _ n p hp))
  rw [affineLineChart_mk, lineChartEvaluation_mk, lineChartEvaluation_mk]
  exact AlgHom.congr_fun (affinePolynomial_chart_evaluation K a b) p

private theorem lineAffineMorphism_chart (a b : K) (ha : a ≠ 0) :
    lineChartEmbedding K ≫ lineAffineMorphism K a b ha =
      Spec.map (CommRingCat.ofHom (affinePolynomialChart K a b).toRingHom) ≫
        lineChartEmbedding K := by
  have h : Proj.awayι (lineGrading K) (X 1) (lineZDegree K) Nat.zero_lt_one ≫
      lineAffineMorphism K a b ha =
    Spec.map (CommRingCat.ofHom (affineLineChart K a b)) ≫
      Proj.awayι (lineGrading K) (X 1) (lineZDegree K) Nat.zero_lt_one := by
    have hf := Proj.awayι_comp_map (affineGraded K a b) (affineGraded_relevant K a b ha)
      Nat.zero_lt_one (X (1 : Fin 2)) (lineZDegree K)
    have natural (t : LineAmbient K) (ht : affineGraded K a b (X 1) = t) :
        Proj.awayι (lineGrading K) t (ht ▸ (affineGraded K a b).map_mem (lineZDegree K))
          Nat.zero_lt_one ≫ lineAffineMorphism K a b ha =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (affineGraded K a b)
          (P := Submonoid.powers (X (1 : Fin 2))) (Q := Submonoid.powers t) (by
            rintro x ⟨n,rfl⟩
            exact ⟨n, by rw [map_pow, ht]⟩))) ≫
          Proj.awayι (lineGrading K) (X 1) (lineZDegree K) Nat.zero_lt_one := by
      subst t
      exact hf
    exact natural _ (affineGraded_X₁ K a b)
  change (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
    Proj.awayι (lineGrading K) (X 1) (lineZDegree K) Nat.zero_lt_one) ≫ _ = _
  rw [Category.assoc, h, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((lineChartEquiv K).toRingHom.comp (affineLineChart K a b))) ≫ _ = _
  rw [affineLineChart_evaluation, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rfl

/-- The actual transformation acts on all original affine point morphisms. -/
@[reassoc] theorem affinePoint_lineAffineMorphism (a b x : K) (ha : a ≠ 0) :
    affinePoint K x ≫ lineAffineMorphism K a b ha = affinePoint K (a*x+b) := by
  rw [affinePoint, Category.assoc, lineAffineMorphism_chart, ← Category.assoc, ← Spec.map_comp]
  have h : (Polynomial.aeval x).comp (affinePolynomialChart K a b) =
      Polynomial.aeval (a*x+b) := by
    apply Polynomial.algHom_ext
    change Polynomial.aeval x (affinePolynomialChart K a b Polynomial.X) = _
    simp [affinePolynomialChart]
  change Spec.map (CommRingCat.ofHom ((Polynomial.aeval x).comp
    (affinePolynomialChart K a b)).toRingHom) ≫ lineChartEmbedding K = _
  rw [h]
  rfl

@[reassoc] theorem infinityPoint_lineAffineMorphism (a b : K) (ha : a ≠ 0) :
    infinityPoint K ≫ lineAffineMorphism K a b ha = infinityPoint K := by
  let p := infinityPoint K ≫ lineAffineMorphism K a b ha
  have hK : p ≫ lineStructureMorphism K = 𝟙 _ := by
    change (infinityPoint K ≫ lineAffineMorphism K a b ha) ≫ lineStructureMorphism K = _
    rw [Category.assoc, lineAffineMorphism_ground]
    change Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom) ≫
      (linePolynomialChart K true ≫ lineStructureMorphism K) = _
    rw [linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact Polynomial.aeval_C _ c
  rcases fieldPoint_eq_affine_or_infinity K p hK with ⟨x,hx⟩ | h
  · have hPre : p ⁻¹ᵁ lineZChart K = ⊥ := by
      change infinityPoint K ⁻¹ᵁ ((lineAffineMorphism K a b ha) ⁻¹ᵁ lineZChart K) = _
      rw [show (lineAffineMorphism K a b ha) ⁻¹ᵁ lineZChart K = lineZChart K by
        change Proj.map (affineGraded K a b) _ ⁻¹ᵁ Proj.basicOpen _ _ = _
        rw [Proj.map_preimage_basicOpen, affineGraded_X₁]
        rfl, infinityPoint_preimage_z]
    rw [hx, affinePoint_preimage_z] at hPre
    have hBot : ComponentStability.groundPoint K ∈ (⊥ : (Spec (CommRingCat.of K)).Opens) :=
      hPre ▸ by trivial
    exact hBot.elim
  · exact h

end WP.Geometry.ProjectiveLineSpecialPoints
