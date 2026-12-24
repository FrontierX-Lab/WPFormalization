import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionIncidence
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutCartesian
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme
import Papers.WP.Proof.Geometry.RelativeProjectiveLineCharts
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity

/-! The projective-line coordinate of the actual local nodal expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open WP.Geometry

variable {B : Type} [CommRing B]
variable (u v : B)

local instance expansionProjectiveLineOriginalRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private def chartOpen (a : B) (right : Bool) :
    Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing B a)) :=
  Spec.map (CommRingCat.ofHom (overlapMap a right).toRingHom)

private theorem chartOpen_factor (a : B) (right : Bool) :
    chartOpen a right = Spec.map (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (NodeTensor.CoordinateRing B a) (BranchLocalization a right))) := by
  rw [chartOpen, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (branchLocalizationIso_toAlgHom_comp a right).symm

private instance (a : B) (right : Bool) :
    IsIso (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom) :=
  (branchLocalizationIso a right).toRingEquiv.toCommRingCatIso.isIso_hom

private instance (a : B) (right : Bool) : IsOpenImmersion (chartOpen a right) := by
  rw [chartOpen_factor a right]
  infer_instance

private def contractOverlap : OriginalRing u v →ₐ[B] LaurentPolynomial B :=
  (leftOverlap v).comp (contractLeft u v)

private def projectiveOverlapMap : LaurentPolynomial (OriginalRing u v) →+* LaurentPolynomial B :=
  LaurentPolynomial.eval₂ (R := OriginalRing u v) (contractOverlap u v).toRingHom
    (RelativeP1.variableUnit B)

@[simp] private theorem projectiveOverlapMap_C (r : OriginalRing u v) :
    projectiveOverlapMap u v (LaurentPolynomial.C r) = contractOverlap u v r :=
  LaurentPolynomial.eval₂_C (R := OriginalRing u v) (contractOverlap u v).toRingHom
    (RelativeP1.variableUnit B) r

private theorem leftIncidence_overlap :
    (leftOverlap v).toRingHom.comp (leftIncidenceMap u v).toRingHom =
      (projectiveOverlapMap u v).comp (RelativeP1.overlapRingMap (OriginalRing u v) true) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change leftOverlap v (leftIncidenceMap u v (C r)) =
      projectiveOverlapMap u v (RelativeP1.overlapRingMap (OriginalRing u v) true (C r))
    rw [leftIncidenceMap_C, RelativeP1.overlapRingMap_C, projectiveOverlapMap_C]
    rfl
  · change leftOverlap v (leftIncidenceMap u v X) =
      projectiveOverlapMap u v (RelativeP1.overlapRingMap (OriginalRing u v) true X)
    simp only [leftIncidenceMap_X, RelativeP1.overlapRingMap_X, ite_true]
    change overlapMap v false (branchCoordinate v false) = _
    rw [overlapMap_branchValue]
    simp [projectiveOverlapMap, RelativeP1.variableUnit]

private theorem rightIncidence_overlap :
    (rightOverlap u).toRingHom.comp (rightIncidenceMap u v).toRingHom =
      (projectiveOverlapMap u v).comp (RelativeP1.overlapRingMap (OriginalRing u v) false) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change rightOverlap u (rightIncidenceMap u v (C r)) =
      projectiveOverlapMap u v (RelativeP1.overlapRingMap (OriginalRing u v) false (C r))
    rw [rightIncidenceMap_C, RelativeP1.overlapRingMap_C, projectiveOverlapMap_C]
    exact AlgHom.congr_fun (contract_agrees_on_overlap u v).symm r
  · change rightOverlap u (rightIncidenceMap u v X) =
      projectiveOverlapMap u v (RelativeP1.overlapRingMap (OriginalRing u v) false X)
    simp only [rightIncidenceMap_X, RelativeP1.overlapRingMap_X, Bool.false_eq_true, ite_false]
    change overlapMap u true (branchCoordinate u true) = _
    rw [overlapMap_branchValue]
    simp [projectiveOverlapMap, RelativeP1.variableUnit]

variable (K : Type) [Field K] (ρ : Polynomial K →+* OriginalRing u v)

private def leftAffineIncidence : Spec (CommRingCat.of (LeftChart v)) ⟶
    Spec (CommRingCat.of (Polynomial (OriginalRing u v))) :=
  Spec.map (CommRingCat.ofHom (leftIncidenceMap u v).toRingHom)

private def rightAffineIncidence : Spec (CommRingCat.of (RightChart u)) ⟶
    Spec (CommRingCat.of (Polynomial (OriginalRing u v))) :=
  Spec.map (CommRingCat.ofHom (rightIncidenceMap u v).toRingHom)

private def leftToProjectiveLine : Spec (CommRingCat.of (LeftChart v)) ⟶
    RelativeP1.Line K (OriginalRing u v) ρ :=
  leftAffineIncidence u v ≫
    RelativeP1.polynomialChart K (OriginalRing u v) ρ true

private def rightToProjectiveLine : Spec (CommRingCat.of (RightChart u)) ⟶
    RelativeP1.Line K (OriginalRing u v) ρ :=
  rightAffineIncidence u v ≫
    RelativeP1.polynomialChart K (OriginalRing u v) ρ false

set_option maxHeartbeats 800000 in
private theorem projectiveChart_condition :
    chartOpen v false ≫ leftToProjectiveLine u v K ρ =
      chartOpen u true ≫ rightToProjectiveLine u v K ρ := by
  rw [leftToProjectiveLine, rightToProjectiveLine, leftAffineIncidence, rightAffineIncidence]
  rw [← Category.assoc, ← Category.assoc, chartOpen, chartOpen,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom ((leftOverlap v).toRingHom.comp _)) ≫ _ =
    Spec.map (CommRingCat.ofHom ((rightOverlap u).toRingHom.comp _)) ≫ _
  rw [leftIncidence_overlap, rightIncidence_overlap,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom (projectiveOverlapMap u v)) ≫ ·)
    (RelativeP1.overlap_square K (OriginalRing u v) ρ).symm

/-- The chartwise incidence maps glue into the actual projective line over the original node. -/
def toProjectiveLine : expandedCurve u v ⟶ RelativeP1.Line K (OriginalRing u v) ρ :=
  pushout.desc (f := chartOpen v false) (g := chartOpen u true)
    (leftToProjectiveLine u v K ρ) (rightToProjectiveLine u v K ρ)
    (projectiveChart_condition u v K ρ)

set_option maxHeartbeats 800000 in
/-- Projecting the incidence morphism to the original node is the actual contraction. -/
theorem toProjectiveLine_ground :
    toProjectiveLine u v K ρ ≫ RelativeP1.toBase K (OriginalRing u v) ρ = contraction u v := by
  apply pushout.hom_ext
  · simp only [toProjectiveLine, leftToProjectiveLine, leftAffineIncidence, contraction,
      Category.assoc, pushout.inl_desc_assoc, pushout.inl_desc, RelativeP1.polynomialChart_ground,
      ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => Polynomial.eval₂_C _ _
  · simp only [toProjectiveLine, rightToProjectiveLine, rightAffineIncidence, contraction,
      Category.assoc, pushout.inr_desc_assoc, pushout.inr_desc, RelativeP1.polynomialChart_ground,
      ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => Polynomial.eval₂_C _ _

set_option backward.isDefEq.respectTransparency true in
private theorem chartOpen_range (a : B) (right : Bool) :
    (chartOpen a right).opensRange = PrimeSpectrum.basicOpen (branchCoordinate a right) := by
  let A := CommRingCat.of (NodeTensor.CoordinateRing B a)
  let c : A := branchCoordinate a right
  let f := Spec.map (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom)
  let g : Spec (CommRingCat.of (Localization.Away c)) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away c)))
  have h : (chartOpen a right).opensRange = (f ≫ g).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun k : Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec A => Set.range k)
      (chartOpen_factor a right)
  have h₂ : (f ≫ g).opensRange = g.opensRange := Scheme.Hom.opensRange_comp_of_isIso f g
  have h₃ : g.opensRange = PrimeSpectrum.basicOpen c :=
    Scheme.Hom.opensRange_localizationAway (R := A) c
  exact h.trans (h₂.trans h₃)

private theorem infinity_preimage_primary :
    RelativeP1.polynomialChart K (OriginalRing u v) ρ true ⁻¹ᵁ
      (RelativeP1.polynomialChart K (OriginalRing u v) ρ false).opensRange =
        PrimeSpectrum.basicOpen (Polynomial.X : Polynomial (OriginalRing u v)) := by
  let h := (RelativeP1.overlap_isPullback K (OriginalRing u v) ρ).flip
  let p := pullback.snd (RelativeP1.polynomialChart K (OriginalRing u v) ρ false)
    (RelativeP1.polynomialChart K (OriginalRing u v) ρ true)
  rw [← Scheme.Hom.opensRange_pullbackSnd, ← RelativeP1.overlapMorphism_range (OriginalRing u v) true]
  have e : (h.isoPullback.hom ≫ p).opensRange =
      (RelativeP1.overlapMorphism (OriginalRing u v) true).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun k : Spec (CommRingCat.of (LaurentPolynomial (OriginalRing u v))) ⟶
      Spec (CommRingCat.of (Polynomial (OriginalRing u v))) => Set.range k) h.isoPullback_hom_snd
  exact (Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.hom p).symm.trans e

private theorem leftAffineIncidence_overlap_preimage :
    leftAffineIncidence u v ⁻¹ᵁ
      (RelativeP1.polynomialChart K (OriginalRing u v) ρ true ⁻¹ᵁ
        (RelativeP1.polynomialChart K (OriginalRing u v) ρ false).opensRange) =
          (chartOpen v false).opensRange := by
  rw [infinity_preimage_primary u v K ρ, chartOpen_range, leftAffineIncidence]
  erw [SpecMap_preimage_basicOpen]
  exact congrArg (fun x : LeftChart v => PrimeSpectrum.basicOpen x) (leftIncidenceMap_X u v)

private theorem rightAffineIncidence_overlap_preimage :
    rightAffineIncidence u v ⁻¹ᵁ
      (RelativeP1.polynomialChart K (OriginalRing u v) ρ false ⁻¹ᵁ
        (RelativeP1.polynomialChart K (OriginalRing u v) ρ true).opensRange) =
          (chartOpen u true).opensRange := by
  rw [RelativeP1.primary_preimage_infinity, chartOpen_range, rightAffineIncidence]
  erw [SpecMap_preimage_basicOpen]
  exact congrArg (fun x : RightChart u => PrimeSpectrum.basicOpen x) (rightIncidenceMap_X u v)

private theorem projectiveIncidenceCharts_isPullback :
    IsPullback (leftAffineIncidence u v) (pushout.inl (chartOpen v false) (chartOpen u true))
      (RelativeP1.polynomialChart K (OriginalRing u v) ρ true) (toProjectiveLine u v K ρ) ∧
    IsPullback (rightAffineIncidence u v) (pushout.inr (chartOpen v false) (chartOpen u true))
      (RelativeP1.polynomialChart K (OriginalRing u v) ρ false) (toProjectiveLine u v K ρ) := by
  apply pushoutCharts_isPullback
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _
  · exact leftAffineIncidence_overlap_preimage u v K ρ
  · exact rightAffineIncidence_overlap_preimage u v K ρ

/-- The original local expansion is the closed incidence inside the genuine relative projective line. -/
theorem toProjectiveLine_isClosedImmersion : IsClosedImmersion (toProjectiveLine u v K ρ) := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (RelativeP1.twoChartCover K (OriginalRing u v) ρ)
  intro b
  cases b
  · change IsClosedImmersion (pullback.snd (toProjectiveLine u v K ρ)
      (RelativeP1.polynomialChart K (OriginalRing u v) ρ false))
    let h := (projectiveIncidenceCharts_isPullback u v K ρ).2.flip
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) h.isoPullback.hom,
      h.isoPullback_hom_snd, rightAffineIncidence]
    exact IsClosedImmersion.spec_of_surjective _ (rightIncidenceMap_surjective u v)
  · change IsClosedImmersion (pullback.snd (toProjectiveLine u v K ρ)
      (RelativeP1.polynomialChart K (OriginalRing u v) ρ true))
    let h := (projectiveIncidenceCharts_isPullback u v K ρ).1.flip
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) h.isoPullback.hom,
      h.isoPullback_hom_snd, leftAffineIncidence]
    exact IsClosedImmersion.spec_of_surjective _ (leftIncidenceMap_surjective u v)

include ρ in
/-- Contraction of the actual marked local nodal expansion is proper. -/
theorem contraction_isProper : IsProper (contraction u v) := by
  rw [← toProjectiveLine_ground u v K ρ]
  let : IsClosedImmersion (toProjectiveLine u v K ρ) := toProjectiveLine_isClosedImmersion u v K ρ
  let : IsProper (NonzeroProjectiveLine.lineStructureMorphism K) :=
    ProjectiveLineRigidity.lineStructure_proper K
  let : IsProper (RelativeP1.toBase K (OriginalRing u v) ρ) := by
    change IsProper (pullback.snd (NonzeroProjectiveLine.lineStructureMorphism K)
      (RelativeP1.basePoint K (OriginalRing u v) ρ))
    infer_instance
  infer_instance

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
