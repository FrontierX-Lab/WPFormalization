import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionProjectiveLine
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCoordinateLocalIso
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionOverlapBaseChange

/-! The original contraction has the genuine projective line as its scheme fibre at a node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable (K : Type) [Field K]

private abbrev A := OriginalRing (0 : K) 0
private abbrev C := NodeTensor.CoordinateRing K (0 : K)

local instance originalZeroNodeRing : CommRing (A K) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing K ((0 : K) * 0)))

/-- The given origin in the original zero node, induced by its original marking. -/
def originalZeroNodePoint : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (A K)) :=
  Spec.map (CommRingCat.ofHom (originalMark (0 : K) 0).toRingHom)

private def affineExceptionalRingMap (b : Bool) : C K →ₐ[K] Polynomial K :=
  Ideal.Quotient.liftₐ (NodeTensor.equationIdeal K 0)
    (Polynomial.aevalAeval (if b then X else 0) (if b then 0 else X)) (by
      change NodeTensor.equationIdeal K 0 ≤ RingHom.ker
        (Polynomial.aevalAeval (if b then X else 0) (if b then 0 else X) :
          Polynomial (Polynomial K) →ₐ[K] Polynomial K).toRingHom
      rw [NodeTensor.equationIdeal, Ideal.span_le]
      rintro _ ⟨rfl⟩
      change Polynomial.aevalAeval (if b then X else 0) (if b then 0 else X)
        (NodeTensor.equation K 0) = (0 : Polynomial K)
      cases b <;> simp [NodeTensor.equation, innerX, outerY])

private theorem affineExceptionalRingMap_x (b : Bool) :
    affineExceptionalRingMap K b (branchCoordinate 0 false) = if b then X else 0 :=
  Polynomial.aevalAeval_X _ _

private theorem affineExceptionalRingMap_y (b : Bool) :
    affineExceptionalRingMap K b (branchCoordinate 0 true) = if b then 0 else X :=
  Polynomial.aevalAeval_Y _ _

private def chartContraction (b : Bool) : A K →ₐ[K] C K :=
  if b then contractLeft (0 : K) 0 else contractRight (0 : K) 0

private theorem affineExceptionalRingMap_contraction (b : Bool) :
    (affineExceptionalRingMap K b).toRingHom.comp (chartContraction K b).toRingHom =
      (Polynomial.C : K →+* Polynomial K).comp (originalMark (0 : K) 0).toRingHom := by
  apply NodeTensor.coordinateRingHom_ext ((0 : K) * 0)
  · intro a
    change affineExceptionalRingMap K b
      (chartContraction K b (algebraMap K (A K) a)) = Polynomial.C (originalMark (0 : K) 0
        (algebraMap K (A K) a))
    rw [(chartContraction K b).commutes, (affineExceptionalRingMap K b).commutes,
      (originalMark (0 : K) 0).commutes]
    rfl
  · change affineExceptionalRingMap K b (chartContraction K b (branchCoordinate _ false)) =
      Polynomial.C (originalMark (0 : K) 0 (branchCoordinate _ false))
    have h : originalMark (0 : K) 0 (branchCoordinate ((0 : K) * 0) false) = 0 :=
      Polynomial.aevalAeval_X _ _
    rw [h, map_zero]
    cases b
    · rw [chartContraction, ite_eq_right (by decide), (contractionChart_branchCoordinates (0 : K) 0).2.2.1,
        affineExceptionalRingMap_x]
      rfl
    · rw [chartContraction, ite_eq_left rfl, (contractionChart_branchCoordinates (0 : K) 0).1]
      simp
  · change affineExceptionalRingMap K b (chartContraction K b (branchCoordinate _ true)) =
      Polynomial.C (originalMark (0 : K) 0 (branchCoordinate _ true))
    have h : originalMark (0 : K) 0 (branchCoordinate ((0 : K) * 0) true) = 0 :=
      Polynomial.aevalAeval_Y _ _
    rw [h, map_zero]
    cases b
    · rw [chartContraction, ite_eq_right (by decide), (contractionChart_branchCoordinates (0 : K) 0).2.2.2]
      simp
    · rw [chartContraction, ite_eq_left rfl, (contractionChart_branchCoordinates (0 : K) 0).2.1,
        affineExceptionalRingMap_y]
      rfl

private def projectiveCoefficient : Polynomial K →+* A K :=
  (algebraMap K (A K)).comp (Polynomial.evalRingHom 0)

private theorem projectiveCoefficient_ground :
    RelativeP1.coefficientMap K (A K) (projectiveCoefficient K) = algebraMap K (A K) := by
  ext a
  change algebraMap K (A K) (Polynomial.eval 0 (Polynomial.C a)) = _
  rw [Polynomial.eval_C]

private def comparison :
    expandedCurve (0 : K) 0 ⟶ RelativeP1.Line K (A K) (projectiveCoefficient K) :=
  toProjectiveLine (0 : K) 0 K (projectiveCoefficient K)

private instance : IsClosedImmersion (comparison K) :=
  toProjectiveLine_isClosedImmersion (0 : K) 0 K (projectiveCoefficient K)

private def expansionChart (b : Bool) : Spec (CommRingCat.of (C K)) ⟶ expandedCurve (0 : K) 0 :=
  if b then pushout.inl (overlapToNodalChart (0 : K) false) (overlapToNodalChart (0 : K) true)
  else pushout.inr (overlapToNodalChart (0 : K) false) (overlapToNodalChart (0 : K) true)

private def incidenceMap (b : Bool) : Polynomial (A K) →ₐ[K] C K :=
  if b then leftIncidenceMap (0 : K) 0 else rightIncidenceMap (0 : K) 0

private theorem expansionChart_comparison (b : Bool) :
    expansionChart K b ≫ comparison K =
      Spec.map (CommRingCat.ofHom (incidenceMap K b).toRingHom) ≫
        RelativeP1.polynomialChart K (A K) (projectiveCoefficient K) b := by
  cases b
  · exact pushout.inr_desc _ _ _
  · exact pushout.inl_desc _ _ _

private def exceptionalChart (b : Bool) :
    Spec (CommRingCat.of (Polynomial K)) ⟶ expandedCurve (0 : K) 0 :=
  Spec.map (CommRingCat.ofHom (affineExceptionalRingMap K b).toRingHom) ≫ expansionChart K b

private theorem exceptionalChart_contraction (b : Bool) :
    exceptionalChart K b ≫ contraction (0 : K) 0 =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) ≫ originalZeroNodePoint K := by
  have hc : expansionChart K b ≫ contraction (0 : K) 0 =
      Spec.map (CommRingCat.ofHom (chartContraction K b).toRingHom) := by
    cases b
    · exact pushout.inr_desc _ _ _
    · exact pushout.inl_desc _ _ _
  rw [exceptionalChart, Category.assoc, hc, originalZeroNodePoint, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : A K →+* Polynomial K => Spec.map (CommRingCat.ofHom f))
    (affineExceptionalRingMap_contraction K b)

private theorem affineExceptionalRingMap_incidence (b : Bool) :
    (affineExceptionalRingMap K b).toRingHom.comp
        ((incidenceMap K b).toRingHom.comp (Polynomial.mapRingHom
          (RelativeP1.coefficientMap K (A K) (projectiveCoefficient K)))) = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change affineExceptionalRingMap K b (incidenceMap K b (Polynomial.map
      (RelativeP1.coefficientMap K (A K) (projectiveCoefficient K)) (Polynomial.C a))) = _
    rw [Polynomial.map_C, projectiveCoefficient_ground, ← Polynomial.algebraMap_apply,
      (incidenceMap K b).commutes, (affineExceptionalRingMap K b).commutes]
    rfl
  · change affineExceptionalRingMap K b (incidenceMap K b (Polynomial.map
      (RelativeP1.coefficientMap K (A K) (projectiveCoefficient K)) Polynomial.X)) = Polynomial.X
    rw [Polynomial.map_X]
    cases b
    · rw [incidenceMap, ite_eq_right (by decide), rightIncidenceMap_X, affineExceptionalRingMap_y]
      rfl
    · rw [incidenceMap, ite_eq_left rfl, leftIncidenceMap_X, affineExceptionalRingMap_x]
      rfl

/-- The projective coordinate of the actual expanded curve at the original node. -/
def exceptionalProjection : expandedCurve (0 : K) 0 ⟶ projectiveLine K :=
  comparison K ≫ RelativeP1.toLine K (A K) (projectiveCoefficient K)

private theorem exceptionalChart_projection (b : Bool) :
    exceptionalChart K b ≫ exceptionalProjection K =
      NonzeroProjectiveLine.linePolynomialChart K b := by
  rw [exceptionalProjection, exceptionalChart, Category.assoc,
    ← Category.assoc (expansionChart K b), expansionChart_comparison,
    Category.assoc, RelativeP1.polynomialChart_original]
  let f : Spec (CommRingCat.of (Polynomial K)) ⟶ Spec (CommRingCat.of (C K)) :=
    Spec.map (CommRingCat.ofHom (affineExceptionalRingMap K b).toRingHom)
  let g : Spec (CommRingCat.of (C K)) ⟶ Spec (CommRingCat.of (Polynomial (A K))) :=
    Spec.map (CommRingCat.ofHom (incidenceMap K b).toRingHom)
  let h : Spec (CommRingCat.of (Polynomial (A K))) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom
      (RelativeP1.coefficientMap K (A K) (projectiveCoefficient K))))
  have e : f ≫ g ≫ h = 𝟙 _ := by
    dsimp only [f, g, h]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ : Polynomial K →+* Polynomial K => Spec.map (CommRingCat.ofHom φ))
      (affineExceptionalRingMap_incidence K b) |>.trans (Spec.map_id _)
  change f ≫ g ≫ h ≫ NonzeroProjectiveLine.linePolynomialChart K b = _
  simpa only [Category.assoc, Category.id_comp] using
    congrArg (fun q => q ≫ NonzeroProjectiveLine.linePolynomialChart K b) e

private theorem exceptionalChart_compatible (b₀ b₁ : Bool) :
    pullback.fst (NonzeroProjectiveLine.linePolynomialChart K b₀)
        (NonzeroProjectiveLine.linePolynomialChart K b₁) ≫ exceptionalChart K b₀ =
      pullback.snd _ _ ≫ exceptionalChart K b₁ := by
  apply (cancel_mono (comparison K)).mp
  apply pullback.hom_ext
  · change ((pullback.fst _ _ ≫ exceptionalChart K b₀) ≫ comparison K) ≫
        RelativeP1.toLine K (A K) (projectiveCoefficient K) =
      ((pullback.snd _ _ ≫ exceptionalChart K b₁) ≫ comparison K) ≫
        RelativeP1.toLine K (A K) (projectiveCoefficient K)
    simp only [Category.assoc]
    change pullback.fst _ _ ≫ exceptionalChart K b₀ ≫ exceptionalProjection K =
      pullback.snd _ _ ≫ exceptionalChart K b₁ ≫ exceptionalProjection K
    rw [exceptionalChart_projection, exceptionalChart_projection]
    exact pullback.condition
  · change ((pullback.fst _ _ ≫ exceptionalChart K b₀) ≫ comparison K) ≫
        RelativeP1.toBase K (A K) (projectiveCoefficient K) =
      ((pullback.snd _ _ ≫ exceptionalChart K b₁) ≫ comparison K) ≫
        RelativeP1.toBase K (A K) (projectiveCoefficient K)
    simp only [Category.assoc, comparison, toProjectiveLine_ground, exceptionalChart_contraction]
    have ground (b : Bool) :
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
          NonzeroProjectiveLine.linePolynomialChart K b ≫
            NonzeroProjectiveLine.lineStructureMorphism K :=
      (NonzeroProjectiveLine.linePolynomialChart_ground K b).symm
    calc
      _ = pullback.fst _ _ ≫ (NonzeroProjectiveLine.linePolynomialChart K b₀ ≫
          NonzeroProjectiveLine.lineStructureMorphism K) ≫ originalZeroNodePoint K :=
        congrArg (fun f => pullback.fst _ _ ≫ f ≫ originalZeroNodePoint K) (ground b₀)
      _ = pullback.snd _ _ ≫ (NonzeroProjectiveLine.linePolynomialChart K b₁ ≫
          NonzeroProjectiveLine.lineStructureMorphism K) ≫ originalZeroNodePoint K := by
        simp only [Category.assoc]
        rw [← Category.assoc (pullback.fst _ _) (NonzeroProjectiveLine.linePolynomialChart K b₀),
          ← Category.assoc (pullback.snd _ _) (NonzeroProjectiveLine.linePolynomialChart K b₁),
          pullback.condition]
      _ = _ := congrArg (fun f => pullback.snd _ _ ≫ f ≫ originalZeroNodePoint K) (ground b₁).symm

/-- The exceptional projective line is included through its two original expansion charts. -/
def exceptionalInclusion : projectiveLine K ⟶ expandedCurve (0 : K) 0 :=
  (NonzeroProjectiveLine.lineTwoChartCover K).glueMorphisms (exceptionalChart K)
    (exceptionalChart_compatible K)

@[reassoc]
private theorem exceptionalInclusion_chart (b : Bool) :
    NonzeroProjectiveLine.linePolynomialChart K b ≫ exceptionalInclusion K = exceptionalChart K b :=
  (NonzeroProjectiveLine.lineTwoChartCover K).ι_glueMorphisms _ _ b

@[reassoc]
theorem exceptionalInclusion_contraction :
    exceptionalInclusion K ≫ contraction (0 : K) 0 =
      NonzeroProjectiveLine.lineStructureMorphism K ≫ originalZeroNodePoint K := by
  apply (NonzeroProjectiveLine.lineTwoChartCover K).hom_ext
  intro b
  change NonzeroProjectiveLine.linePolynomialChart K b ≫ _ =
      NonzeroProjectiveLine.linePolynomialChart K b ≫ _
  rw [← Category.assoc, exceptionalInclusion_chart, exceptionalChart_contraction,
    ← Category.assoc, NonzeroProjectiveLine.linePolynomialChart_ground]
  rfl

@[reassoc]
theorem exceptionalInclusion_projection :
    exceptionalInclusion K ≫ exceptionalProjection K = 𝟙 _ := by
  apply (NonzeroProjectiveLine.lineTwoChartCover K).hom_ext
  intro b
  change NonzeroProjectiveLine.linePolynomialChart K b ≫ _ =
    NonzeroProjectiveLine.linePolynomialChart K b ≫ _
  rw [← Category.assoc, exceptionalInclusion_chart, exceptionalChart_projection, Category.comp_id]

private theorem comparison_ground :
    comparison K ≫ RelativeP1.toBase K (A K) (projectiveCoefficient K) = contraction (0 : K) 0 :=
  toProjectiveLine_ground (0 : K) 0 K (projectiveCoefficient K)

private theorem exceptionalProjection_ground :
    exceptionalProjection K ≫ NonzeroProjectiveLine.lineStructureMorphism K =
      contraction (0 : K) 0 ≫ RelativeP1.basePoint K (A K) (projectiveCoefficient K) := by
  rw [exceptionalProjection, Category.assoc]
  change comparison K ≫ (pullback.fst _ _ ≫ _) = _
  rw [pullback.condition]
  change comparison K ≫ (RelativeP1.toBase K (A K) (projectiveCoefficient K) ≫ _) = _
  rw [← Category.assoc, comparison_ground]

private theorem originalZeroNodePoint_ground :
    originalZeroNodePoint K ≫ RelativeP1.basePoint K (A K) (projectiveCoefficient K) = 𝟙 _ := by
  rw [originalZeroNodePoint, RelativeP1.basePoint, projectiveCoefficient_ground, ← Spec.map_comp,
    ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (originalMark (0 : K) 0).commutes

/-- The scheme fibre over the original node is the genuine projective line over its coefficient field. -/
theorem exceptionalFibre_isPullback :
    IsPullback (exceptionalInclusion K) (NonzeroProjectiveLine.lineStructureMorphism K)
      (contraction (0 : K) 0) (originalZeroNodePoint K) := by
  let c := contraction (0 : K) 0
  let j := originalZeroNodePoint K
  let l := NonzeroProjectiveLine.lineStructureMorphism K
  let w : CommSq (exceptionalInclusion K) l c j := ⟨exceptionalInclusion_contraction K⟩
  let m := pullback.lift (exceptionalInclusion K) l w.w
  let n := pullback.fst c j ≫ exceptionalProjection K
  have hn : n ≫ l = pullback.snd c j := by
    dsimp only [n, l]
    rw [Category.assoc, exceptionalProjection_ground, ← Category.assoc, pullback.condition,
      Category.assoc, originalZeroNodePoint_ground, Category.comp_id]
  have hnc : n ≫ exceptionalInclusion K = pullback.fst c j := by
    apply (cancel_mono (comparison K)).mp
    apply pullback.hom_ext
    · change ((n ≫ exceptionalInclusion K) ≫ comparison K) ≫
        RelativeP1.toLine K (A K) (projectiveCoefficient K) =
      (pullback.fst c j ≫ comparison K) ≫ RelativeP1.toLine K (A K) (projectiveCoefficient K)
      simp only [Category.assoc]
      change n ≫ exceptionalInclusion K ≫ exceptionalProjection K = n
      rw [exceptionalInclusion_projection, Category.comp_id]
    · change ((n ≫ exceptionalInclusion K) ≫ comparison K) ≫
        RelativeP1.toBase K (A K) (projectiveCoefficient K) =
      (pullback.fst c j ≫ comparison K) ≫ RelativeP1.toBase K (A K) (projectiveCoefficient K)
      simp only [Category.assoc, comparison_ground, exceptionalInclusion_contraction]
      change n ≫ l ≫ j = pullback.fst c j ≫ c
      rw [← Category.assoc, hn, pullback.condition]
  let e : projectiveLine K ≅ pullback c j :=
    { hom := m
      inv := n
      hom_inv_id := by
        dsimp only [m, n]
        rw [pullback.lift_fst_assoc, exceptionalInclusion_projection]
      inv_hom_id := by
        apply pullback.hom_ext
        · dsimp only [m]
          rw [Category.assoc, pullback.lift_fst, hnc, Category.id_comp]
        · dsimp only [m]
          rw [Category.assoc, pullback.lift_snd, hn, Category.id_comp] }
  exact IsPullback.of_iso_pullback w e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

private def polynomialPoint (a : K) : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval a : Polynomial K →ₐ[K] K).toRingHom)

private theorem rightOverlap_x_zero :
    rightOverlap (0 : K) (branchCoordinate 0 false) = 0 := by
  change Polynomial.aevalAeval (LaurentPolynomial.C (0 : K) * LaurentPolynomial.T 1)
    (LaurentPolynomial.T (-1)) (innerX K) = 0
  rw [innerX, Polynomial.aevalAeval_X, map_zero, zero_mul]

private theorem rightLaurentMark_eq :
    (laurentMark K).toRingHom.comp (rightOverlap (0 : K)).toRingHom =
      (Polynomial.aeval (1 : K) : Polynomial K →ₐ[K] K).toRingHom.comp
        (affineExceptionalRingMap K false).toRingHom := by
  apply NodeTensor.coordinateRingHom_ext (0 : K)
  · intro a
    change laurentMark K (rightOverlap (0 : K) (algebraMap K (C K) a)) =
      Polynomial.aeval (1 : K) (affineExceptionalRingMap K false (algebraMap K (C K) a))
    rw [(rightOverlap (0 : K)).commutes, (laurentMark K).commutes,
      (affineExceptionalRingMap K false).commutes,
      (Polynomial.aeval (1 : K) : Polynomial K →ₐ[K] K).commutes]
  · change laurentMark K (rightOverlap (0 : K) (branchCoordinate 0 false)) =
      Polynomial.aeval (1 : K) (affineExceptionalRingMap K false (branchCoordinate 0 false))
    rw [rightOverlap_x_zero, affineExceptionalRingMap_x]
    simp
  · change laurentMark K (overlapMap (0 : K) true (branchCoordinate 0 true)) =
      Polynomial.aeval (1 : K) (affineExceptionalRingMap K false (branchCoordinate 0 true))
    rw [overlapMap_branchValue, affineExceptionalRingMap_y]
    simp [laurentMark]

/-- The original new mark is the actual point 1 of this exceptional projective line. -/
theorem exceptionalInclusion_one :
    affinePoint K 1 ≫ exceptionalInclusion K = expandedMark (0 : K) 0 := by
  change (polynomialPoint K 1 ≫ NonzeroProjectiveLine.linePolynomialChart K false) ≫
    exceptionalInclusion K = _
  rw [Category.assoc, exceptionalInclusion_chart, expandedMark_right, exceptionalChart]
  change polynomialPoint K 1 ≫ Spec.map (CommRingCat.ofHom
      (affineExceptionalRingMap K false).toRingHom) ≫ expansionChart K false =
    Spec.map (CommRingCat.ofHom (laurentMark K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (rightOverlap (0 : K)).toRingHom) ≫ expansionChart K false
  rw [← Category.assoc, ← Category.assoc, polynomialPoint, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, rightLaurentMark_eq]

/-- Each surviving affine branch in the actual zero-parameter expansion. -/
def expandedZeroSurvivingBranch (b : Bool) :
    Spec (CommRingCat.of (Polynomial K)) ⟶ expandedCurve (0 : K) 0 :=
  Spec.map (CommRingCat.ofHom (affineExceptionalRingMap K (!b)).toRingHom) ≫ expansionChart K b

private theorem exceptionalChart_survivingBranch_origin (b : Bool) :
    polynomialPoint K 0 ≫ exceptionalChart K b =
      polynomialPoint K 0 ≫ expandedZeroSurvivingBranch K b := by
  have h := show (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom.comp
      (affineExceptionalRingMap K b).toRingHom =
      (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom.comp
        (affineExceptionalRingMap K (!b)).toRingHom by
    apply NodeTensor.coordinateRingHom_ext (0 : K)
    · intro a
      change Polynomial.aeval (0 : K) (affineExceptionalRingMap K b (algebraMap K (C K) a)) =
        Polynomial.aeval (0 : K) (affineExceptionalRingMap K (!b) (algebraMap K (C K) a))
      rw [(affineExceptionalRingMap K b).commutes, (affineExceptionalRingMap K (!b)).commutes]
    · change Polynomial.aeval (0 : K) (affineExceptionalRingMap K b (branchCoordinate 0 false)) =
        Polynomial.aeval (0 : K) (affineExceptionalRingMap K (!b) (branchCoordinate 0 false))
      rw [affineExceptionalRingMap_x, affineExceptionalRingMap_x]
      cases b <;> simp
    · change Polynomial.aeval (0 : K) (affineExceptionalRingMap K b (branchCoordinate 0 true)) =
        Polynomial.aeval (0 : K) (affineExceptionalRingMap K (!b) (branchCoordinate 0 true))
      rw [affineExceptionalRingMap_y, affineExceptionalRingMap_y]
      cases b <;> simp
  rw [exceptionalChart, expandedZeroSurvivingBranch, ← Category.assoc, ← Category.assoc,
    polynomialPoint, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, h]

/-- The original branch in the first affine chart meets the exceptional line at infinity. -/
theorem exceptionalInclusion_infinity_attachment :
    infinityPoint K ≫ exceptionalInclusion K =
      polynomialPoint K 0 ≫ expandedZeroSurvivingBranch K true := by
  change (polynomialPoint K 0 ≫ NonzeroProjectiveLine.linePolynomialChart K true) ≫
    exceptionalInclusion K = _
  rw [Category.assoc, exceptionalInclusion_chart, exceptionalChart_survivingBranch_origin]

/-- The original branch in the second affine chart meets the exceptional line at zero. -/
theorem exceptionalInclusion_zero_attachment :
    affinePoint K 0 ≫ exceptionalInclusion K =
      polynomialPoint K 0 ≫ expandedZeroSurvivingBranch K false := by
  change (polynomialPoint K 0 ≫ NonzeroProjectiveLine.linePolynomialChart K false) ≫
    exceptionalInclusion K = _
  rw [Category.assoc, exceptionalInclusion_chart, exceptionalChart_survivingBranch_origin]

/-- The exceptional component, with its two branch attachments and actual new mark, has
no nontrivial automorphism over the coefficient field. -/
theorem exceptionalFibre_marked_rigid (e : projectiveLine K ≅ projectiveLine K)
    (hK : e.hom ≫ NonzeroProjectiveLine.lineStructureMorphism K =
      NonzeroProjectiveLine.lineStructureMorphism K)
    (h0 : (affinePoint K 0 ≫ e.hom) ≫ exceptionalInclusion K =
      polynomialPoint K 0 ≫ expandedZeroSurvivingBranch K false)
    (h1 : (affinePoint K 1 ≫ e.hom) ≫ exceptionalInclusion K = expandedMark (0 : K) 0)
    (hinf : (infinityPoint K ≫ e.hom) ≫ exceptionalInclusion K =
      polynomialPoint K 0 ≫ expandedZeroSurvivingBranch K true) : e = Iso.refl _ := by
  have : Mono (exceptionalInclusion K) :=
    mono_of_mono_fac (exceptionalInclusion_projection K)
  apply ProjectiveLineRigidity.three_point_rigidity K e hK <;> apply (cancel_mono (exceptionalInclusion K)).mp
  · exact h0.trans (exceptionalInclusion_zero_attachment K).symm
  · exact h1.trans (exceptionalInclusion_one K).symm
  · exact hinf.trans (exceptionalInclusion_infinity_attachment K).symm

/-- The original Laurent overlap on the zero expansion is exactly the
nonzero affine chart of its actual exceptional projective line. -/
theorem expandedZeroMarkChart_through_exceptionalLine :
    expandedMarkChart (0 : K) 0 =
      Spec.map (CommRingCat.ofHom (NonzeroProjectiveLine.lineLaurentPolynomial K false)) ≫
        NonzeroProjectiveLine.linePolynomialChart K false ≫ exceptionalInclusion K := by
  have h := exceptionalInclusion_chart K false
  have hR : expandedMarkChart (0 : K) 0 =
      Spec.map (CommRingCat.ofHom (rightOverlap (0 : K)).toRingHom) ≫ expansionChart K false := by
    rw [expandedMarkChart, pushout.condition]
    rfl
  rw [hR, h, exceptionalChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun g => Spec.map (CommRingCat.ofHom g) ≫ expansionChart K false)
  apply NodeTensor.coordinateRingHom_ext (0 : K)
  · intro a
    change rightOverlap (0 : K) (algebraMap K (C K) a) =
      NonzeroProjectiveLine.lineLaurentPolynomial K false (affineExceptionalRingMap K false (algebraMap K (C K) a))
    rw [(rightOverlap (0 : K)).commutes, (affineExceptionalRingMap K false).commutes]
    exact ((Polynomial.aeval (LaurentPolynomial.T (-1)) : Polynomial K →ₐ[K] LaurentPolynomial K).commutes a).symm
  · change rightOverlap (0 : K) (branchCoordinate 0 false) =
      NonzeroProjectiveLine.lineLaurentPolynomial K false (affineExceptionalRingMap K false (branchCoordinate 0 false))
    rw [rightOverlap_x_zero, affineExceptionalRingMap_x]
    simp
  · change overlapMap (0 : K) true (branchCoordinate 0 true) =
      NonzeroProjectiveLine.lineLaurentPolynomial K false (affineExceptionalRingMap K false (branchCoordinate 0 true))
    rw [overlapMap_branchValue, affineExceptionalRingMap_y]
    simp [NonzeroProjectiveLine.lineLaurentPolynomial]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
