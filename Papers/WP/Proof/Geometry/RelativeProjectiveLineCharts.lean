import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangeLaurentRestriction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped WP.Geometry.NonzeroProjectiveLine
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps
namespace WP.Geometry.RelativeP1
open ProjectiveNodeComponents

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

def coefficientMap : K →+* R := ρ.comp Polynomial.C

def basePoint : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (coefficientMap K R ρ))

/-- The independent relative projective line is the ACTUAL base change of the original Proj. -/
abbrev Line := pullback (NonzeroProjectiveLine.lineStructureMorphism K) (basePoint K R ρ)
def toLine : Line K R ρ ⟶ projectiveLine K := pullback.fst _ _
def toBase : Line K R ρ ⟶ Spec (CommRingCat.of R) := pullback.snd _ _

abbrev Chart (b : Bool) := pullback (toLine K R ρ) (NonzeroProjectiveLine.linePolynomialChart K b)
def chartToRelative (b : Bool) : Chart K R ρ b ⟶ Line K R ρ := pullback.fst _ _
def chartToPolynomial (b : Bool) : Chart K R ρ b ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  pullback.snd _ _

scoped instance chartToRelative_open (b : Bool) : IsOpenImmersion (chartToRelative K R ρ b) := by
  have : IsOpenImmersion (NonzeroProjectiveLine.linePolynomialChart K b) := inferInstance
  dsimp only [chartToRelative]
  infer_instance
open scoped WP.Geometry.RelativeP1

theorem chart_isPullback (b : Bool) : IsPullback (chartToPolynomial K R ρ b)
    (chartToRelative K R ρ b ≫ toBase K R ρ)
      (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) (basePoint K R ρ) := by
  have h := (IsPullback.of_hasPullback (toLine K R ρ)
    (NonzeroProjectiveLine.linePolynomialChart K b)).flip.paste_vert
      (IsPullback.of_hasPullback (NonzeroProjectiveLine.lineStructureMorphism K) (basePoint K R ρ))
  change IsPullback (chartToPolynomial K R ρ b) (chartToRelative K R ρ b ≫ toBase K R ρ)
    (NonzeroProjectiveLine.linePolynomialChart K b ≫ NonzeroProjectiveLine.lineStructureMorphism K)
      (basePoint K R ρ) at h
  rw [NonzeroProjectiveLine.linePolynomialChart_ground] at h
  exact h

/-- The stock polynomial tensor comparison with the actual, fixed coefficient action. -/
def polynomialPullbackIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      (basePoint K R ρ) ≅ Spec (CommRingCat.of (Polynomial R)) := by
  letI : Algebra K R := (coefficientMap K R ρ).toAlgebra
  exact NonzeroProjectiveLine.genericPolynomialFibreIso K R

@[reassoc] theorem polynomialPullbackIso_inv_fst : (polynomialPullbackIso K R ρ).inv ≫
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      (basePoint K R ρ) =
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap K R ρ))) := by
  let : Algebra K R := (coefficientMap K R ρ).toAlgebra
  exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_fst K R

@[reassoc] theorem polynomialPullbackIso_inv_snd : (polynomialPullbackIso K R ρ).inv ≫
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
      (basePoint K R ρ) = Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
  let : Algebra K R := (coefficientMap K R ρ).toAlgebra
  exact NonzeroProjectiveLine.genericPolynomialFibreIso_inv_snd K R

/-- Both actual projections are retained by the genuine polynomial tensor comparison. -/
def chartIso (b : Bool) : Chart K R ρ b ≅ Spec (CommRingCat.of (Polynomial R)) :=
  (chart_isPullback K R ρ b).isoPullback ≪≫ polynomialPullbackIso K R ρ

@[reassoc] theorem chartIso_inv_polynomial (b : Bool) :
    (chartIso K R ρ b).inv ≫ chartToPolynomial K R ρ b =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap K R ρ))) := by
  rw [chartIso, Iso.trans_inv, Category.assoc,
    (chart_isPullback K R ρ b).isoPullback_inv_fst]
  exact polynomialPullbackIso_inv_fst K R ρ

@[reassoc] theorem chartIso_inv_ground (b : Bool) :
    (chartIso K R ρ b).inv ≫ chartToRelative K R ρ b ≫ toBase K R ρ =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
  rw [chartIso, Iso.trans_inv, Category.assoc,
    (chart_isPullback K R ρ b).isoPullback_inv_snd]
  exact polynomialPullbackIso_inv_snd K R ρ

def polynomialChart (b : Bool) : Spec (CommRingCat.of (Polynomial R)) ⟶ Line K R ρ :=
  (chartIso K R ρ b).inv ≫ chartToRelative K R ρ b

scoped instance polynomialChart_open (b : Bool) : IsOpenImmersion (polynomialChart K R ρ b) := by
  dsimp only [polynomialChart]
  infer_instance
open scoped WP.Geometry.RelativeP1

@[reassoc] theorem polynomialChart_ground (b : Bool) : polynomialChart K R ρ b ≫ toBase K R ρ =
    Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := chartIso_inv_ground K R ρ b

@[reassoc] theorem polynomialChart_original (b : Bool) : polynomialChart K R ρ b ≫ toLine K R ρ =
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap K R ρ))) ≫
      NonzeroProjectiveLine.linePolynomialChart K b := by
  rw [polynomialChart, Category.assoc]
  have h := pullback.condition (f := toLine K R ρ)
    (g := NonzeroProjectiveLine.linePolynomialChart K b)
  change chartToRelative K R ρ b ≫ toLine K R ρ =
    chartToPolynomial K R ρ b ≫ NonzeroProjectiveLine.linePolynomialChart K b at h
  rw [h, ← Category.assoc, chartIso_inv_polynomial]

theorem polynomialChart_range (b : Bool) : (polynomialChart K R ρ b).opensRange =
    toLine K R ρ ⁻¹ᵁ (NonzeroProjectiveLine.linePolynomialChart K b).opensRange := by
  change (((chartIso K R ρ b).inv ≫ chartToRelative K R ρ b).opensRange) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Scheme.Hom.opensRange_pullbackFst _ _

/-- The two affine charts cover the WHOLE relative scheme, including non-field bases. -/
def twoChartCover : (Line K R ρ).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => Spec (CommRingCat.of (Polynomial R)))
    (polynomialChart K R ρ) (by
      intro x
      obtain ⟨b, z, hz⟩ := (NonzeroProjectiveLine.lineTwoChartCover K).exists_eq (toLine K R ρ x)
      have hx : x ∈ (polynomialChart K R ρ b).opensRange := by
        rw [polynomialChart_range]
        exact ⟨z, hz⟩
      exact ⟨b, hx⟩) (by intro b; infer_instance)



/-- The actual Laurent unit, with both inverse equations. -/
def variableUnit : (LaurentPolynomial R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; rfl
  inv_val := by rw [← LaurentPolynomial.T_add]; rfl

def coefficientLaurent : LaurentPolynomial K →+* LaurentPolynomial R :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (coefficientMap K R ρ)) (variableUnit R)

@[simp] theorem coefficientLaurent_C (c : K) :
    coefficientLaurent K R ρ (LaurentPolynomial.C c) =
      LaurentPolynomial.C (coefficientMap K R ρ c) := LaurentPolynomial.eval₂_C _ _ _

@[simp] theorem coefficientLaurent_T_one :
    coefficientLaurent K R ρ (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
  rw [coefficientLaurent, LaurentPolynomial.eval₂_T]
  simp only [zpow_one]
  rfl

@[simp] theorem coefficientLaurent_T_neg_one :
    coefficientLaurent K R ρ (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-1) := by
  rw [coefficientLaurent, LaurentPolynomial.eval₂_T]
  simp only [zpow_neg_one]
  rfl

def overlapRingMap (b : Bool) : Polynomial R →+* LaurentPolynomial R :=
  (Polynomial.aeval (if b then LaurentPolynomial.T 1 else LaurentPolynomial.T (-1)) :
    Polynomial R →ₐ[R] LaurentPolynomial R).toRingHom

def overlapMorphism (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
    Spec (CommRingCat.of (Polynomial R)) := Spec.map (CommRingCat.ofHom (overlapRingMap R b))

@[simp] theorem overlapRingMap_C (b : Bool) (r : R) :
    overlapRingMap R b (C r) = LaurentPolynomial.C r := Polynomial.aeval_C _ _

@[simp] theorem overlapRingMap_X (b : Bool) : overlapRingMap R b X =
    if b then LaurentPolynomial.T 1 else LaurentPolynomial.T (-1) := Polynomial.aeval_X _

theorem originalOverlap_C (b : Bool) (c : K) :
    NonzeroProjectiveLine.lineLaurentPolynomial K b (C c) = LaurentPolynomial.C c := by
  change Polynomial.aeval _ (C c) = _
  exact Polynomial.aeval_C _ _

theorem originalOverlap_X (b : Bool) : NonzeroProjectiveLine.lineLaurentPolynomial K b X =
    if b then LaurentPolynomial.T 1 else LaurentPolynomial.T (-1) := by
  change Polynomial.aeval _ X = _
  exact Polynomial.aeval_X _

/-- Coefficient base change preserves the WHOLE original Laurent overlap maps. -/
theorem coefficient_overlap (b : Bool) :
    (coefficientLaurent K R ρ).comp (NonzeroProjectiveLine.lineLaurentPolynomial K b) =
      (overlapRingMap R b).comp (Polynomial.mapRingHom (coefficientMap K R ρ)) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp only [RingHom.comp_apply, originalOverlap_C, coefficientLaurent_C,
      Polynomial.coe_mapRingHom, Polynomial.map_C, overlapRingMap_C]
  · simp only [RingHom.comp_apply, originalOverlap_X,
      Polynomial.coe_mapRingHom, Polynomial.map_X, overlapRingMap_X]
    cases b
    · exact coefficientLaurent_T_neg_one K R ρ
    · exact coefficientLaurent_T_one K R ρ

theorem overlap_coefficient_square (b : Bool) :
    overlapMorphism R b ≫
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap K R ρ))) =
        Spec.map (CommRingCat.ofHom (coefficientLaurent K R ρ)) ≫
          Spec.map (CommRingCat.ofHom (NonzeroProjectiveLine.lineLaurentPolynomial K b)) := by
  rw [overlapMorphism, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact congrArg CommRingCat.ofHom (coefficient_overlap K R ρ b).symm

@[reassoc] theorem overlap_ground (b : Bool) : overlapMorphism R b ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))) := by
  rw [overlapMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact overlapRingMap_C R b r

/-- The old P1 square is base-changed as a WHOLE scheme-valued equality. -/
theorem overlap_square : overlapMorphism R false ≫ polynomialChart K R ρ false =
    overlapMorphism R true ≫ polynomialChart K R ρ true := by
  apply pullback.hom_ext
  · change (overlapMorphism R false ≫ polynomialChart K R ρ false) ≫ toLine K R ρ =
      (overlapMorphism R true ≫ polynomialChart K R ρ true) ≫ toLine K R ρ
    simp only [Category.assoc, polynomialChart_original]
    rw [← Category.assoc, overlap_coefficient_square, Category.assoc,
      NonzeroProjectiveLine.lineLaurent_square, ← Category.assoc,
      ← overlap_coefficient_square, Category.assoc]
  · change (overlapMorphism R false ≫ polynomialChart K R ρ false) ≫ toBase K R ρ =
      (overlapMorphism R true ≫ polynomialChart K R ρ true) ≫ toBase K R ρ
    rw [Category.assoc, polynomialChart_ground, overlap_ground,
      Category.assoc, polynomialChart_ground, overlap_ground]

theorem positive_overlap : overlapRingMap R true = Polynomial.toLaurent := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change overlapRingMap R true (C r) = Polynomial.toLaurent (C r)
    rw [overlapRingMap_C, Polynomial.toLaurent_C]
  · rw [overlapRingMap_X, Polynomial.toLaurent_X]
    rfl

theorem negative_overlap : overlapRingMap R false =
    LaurentPolynomial.invert.toRingHom.comp (overlapRingMap R true) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change overlapRingMap R false (C r) =
      LaurentPolynomial.invert (overlapRingMap R true (C r))
    rw [overlapRingMap_C, overlapRingMap_C]
    exact (LaurentPolynomial.invert.commutes r).symm
  · rw [RingHom.comp_apply, overlapRingMap_X, overlapRingMap_X]
    exact (LaurentPolynomial.invert_T 1).symm

scoped instance overlapMorphism_open (b : Bool) : IsOpenImmersion (overlapMorphism R b) := by
  cases b
  · rw [overlapMorphism, negative_overlap, CommRingCat.ofHom_comp, Spec.map_comp]
    have : IsIso (Spec.map (CommRingCat.ofHom
        (LaurentPolynomial.invert (R := R)).toRingHom)) :=
      (Scheme.Spec.mapIso
        (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.op).isIso_hom
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (overlapRingMap R true))) := by
      rw [positive_overlap]
      exact IsOpenImmersion.of_isLocalization (R := Polynomial R) (S := LaurentPolynomial R) X
    infer_instance
  · rw [overlapMorphism, positive_overlap]
    exact IsOpenImmersion.of_isLocalization (R := Polynomial R) (S := LaurentPolynomial R) X
open scoped WP.Geometry.RelativeP1

theorem overlapMorphism_range (b : Bool) : (overlapMorphism R b).opensRange =
    PrimeSpectrum.basicOpen (X : Polynomial R) := by
  apply TopologicalSpace.Opens.ext
  change Set.range (overlapMorphism R b) = _
  cases b
  · have h : overlapMorphism R false =
        Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := R)).toRingHom) ≫
          WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps.laurentToPolynomial R := by
      rw [overlapMorphism, negative_overlap, positive_overlap,
        CommRingCat.ofHom_comp, Spec.map_comp]
      rfl
    have : IsIso (Spec.map (CommRingCat.ofHom
        (LaurentPolynomial.invert (R := R)).toRingHom)) :=
      (Scheme.Spec.mapIso
        (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.op).isIso_hom
    rw [h]
    change Set.range (fun x =>
      WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps.laurentToPolynomial R
        (Spec.map (CommRingCat.ofHom
          (LaurentPolynomial.invert (R := R)).toRingHom) x)) = _
    have hr := Set.range_comp
      (WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps.laurentToPolynomial R)
      (Spec.map (CommRingCat.ofHom
        (LaurentPolynomial.invert (R := R)).toRingHom))
    have hs := (Spec.map (CommRingCat.ofHom
      (LaurentPolynomial.invert (R := R)).toRingHom)).homeomorph.surjective
    change Function.Surjective (Spec.map (CommRingCat.ofHom
      (LaurentPolynomial.invert (R := R)).toRingHom)) at hs
    rw [Set.range_eq_univ.mpr hs, Set.image_univ] at hr
    exact hr.trans (congrArg TopologicalSpace.Opens.carrier
      (WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps.laurentToPolynomial_range R))
  · have h : overlapMorphism R true =
        WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps.laurentToPolynomial R := by
      rw [overlapMorphism, positive_overlap]
      rfl
    rw [h]
    exact congrArg TopologicalSpace.Opens.carrier
      (WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps.laurentToPolynomial_range R)

theorem primary_preimage_infinity : polynomialChart K R ρ false ⁻¹ᵁ
    (polynomialChart K R ρ true).opensRange = PrimeSpectrum.basicOpen (X : Polynomial R) := by
  rw [polynomialChart_range, ← Scheme.Hom.comp_preimage, polynomialChart_original,
    Scheme.Hom.comp_preimage, NonzeroProjectiveLine.linePolynomialChart_infinity_range]
  change Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (coefficientMap K R ρ))) ⁻¹ᵁ
    (ProjectiveNodeComponents.lineChartEmbedding K ⁻¹ᵁ
      ProjectiveLineSpecialPoints.infinityOpen K) = _
  rw [ProjectiveLineSpecialPoints.lineChart_preimage_infinityOpen]
  erw [SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (Polynomial.map (coefficientMap K R ρ) X) = _
  rw [Polynomial.map_X]

theorem overlap_isPullback : IsPullback (overlapMorphism R true) (overlapMorphism R false)
    (polynomialChart K R ρ true) (polynomialChart K R ρ false) := by
  apply IsOpenImmersion.isPullback
  · exact overlap_square K R ρ
  · rw [overlapMorphism_range]
    exact primary_preimage_infinity K R ρ

end WP.Geometry.RelativeP1
