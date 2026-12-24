import Papers.WP.Proof.Geometry.RelativeProjectiveLineCharts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps WP.Geometry.RelativeP1
namespace WP.Geometry.UnitConicP1

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)
  (a : Rˣ) (ha : (a : R) = BaseChange.scalarValue K R ρ)

/-- Polynomial rescaling by a genuine unit of the arbitrary base ring. -/
def scale : Polynomial R ≃ₐ[R] Polynomial R :=
  Polynomial.algEquivOfCompEqX (C (a : R) * X) (C (↑a⁻¹ : R) * X)
    (by simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        rw [← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, map_one, one_mul])
    (by simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        rw [← mul_assoc, ← Polynomial.C_mul, Units.inv_mul, map_one, one_mul])

@[simp] theorem scale_X : scale R a X = C (a : R) * X := Polynomial.aeval_X _
@[simp] theorem scale_symm_X : (scale R a).symm X = C (↑a⁻¹ : R) * X :=
  Polynomial.aeval_X _

def scaleIso : Spec (CommRingCat.of (Polynomial R)) ≅ Spec (CommRingCat.of (Polynomial R)) :=
  Scheme.Spec.mapIso (scale R a).toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem scale_ground : (scaleIso R a).hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
  change Spec.map (CommRingCat.ofHom (scale R a).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun r => (scale R a).commutes r)

@[reassoc] theorem scale_inv_ground : (scaleIso R a).inv ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
  change Spec.map (CommRingCat.ofHom (scale R a).symm.toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun r => (scale R a).symm.commutes r)

/-- This is the actual scaled inversion of the Laurent coordinate. -/
def flipRing : LaurentPolynomial R →+* LaurentPolynomial R :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    ((Units.map LaurentPolynomial.C.toMonoidHom a⁻¹) * (RelativeP1.variableUnit R)⁻¹)

@[simp] theorem flip_C (r : R) : flipRing R a (LaurentPolynomial.C r) =
    LaurentPolynomial.C r := LaurentPolynomial.eval₂_C _ _ _

@[simp] theorem flip_T : flipRing R a (LaurentPolynomial.T 1) =
    LaurentPolynomial.C (↑a⁻¹ : R) * LaurentPolynomial.T (-1) := by
  rw [flipRing, LaurentPolynomial.eval₂_T]
  simp only [zpow_one]
  rfl

@[simp] theorem flip_T_neg : flipRing R a (LaurentPolynomial.T (-1)) =
    LaurentPolynomial.C (a : R) * LaurentPolynomial.T 1 := by
  rw [flipRing, LaurentPolynomial.eval₂_T]
  simp only [zpow_neg_one]
  change LaurentPolynomial.T 1 * LaurentPolynomial.C (a : R) = _
  exact mul_comm _ _

theorem flip_involutive : (flipRing R a).comp (flipRing R a) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : Polynomial R))
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change flipRing R a (flipRing R a (Polynomial.toLaurent (C r))) =
      Polynomial.toLaurent (C r)
    rw [Polynomial.toLaurent_C, flip_C, flip_C]
  · change flipRing R a (flipRing R a (Polynomial.toLaurent X)) = Polynomial.toLaurent X
    rw [Polynomial.toLaurent_X, flip_T, map_mul, flip_C, flip_T_neg,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

def flipEquiv : LaurentPolynomial R ≃+* LaurentPolynomial R where
  __ := flipRing R a
  invFun := flipRing R a
  left_inv x := RingHom.congr_fun (flip_involutive R a) x
  right_inv x := RingHom.congr_fun (flip_involutive R a) x

def flipIso : Spec (CommRingCat.of (LaurentPolynomial R)) ≅
    Spec (CommRingCat.of (LaurentPolynomial R)) :=
  Scheme.Spec.mapIso (flipEquiv R a).toCommRingCatIso.op

include ha in
/-- The genuine Z-chart equation makes both central coordinates units. -/
theorem central_coordinates_units :
    IsUnit (Ideal.Quotient.mk (NodeTensor.equationIdeal R (BaseChange.scalarValue K R ρ))
      (innerX R)) ∧
    IsUnit (Ideal.Quotient.mk (NodeTensor.equationIdeal R (BaseChange.scalarValue K R ρ))
      (outerY R)) := by
  have h := NodeTensor.coordinate_relation R (BaseChange.scalarValue K R ρ)
  have hu : IsUnit (algebraMap R (BaseChange.AffineQuotient K R ρ)
      (BaseChange.scalarValue K R ρ)) := by
    exact (ha ▸ a.isUnit).map (algebraMap R (BaseChange.AffineQuotient K R ρ))
  rw [← h] at hu
  exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩

include ha in
theorem z_le_infinity (b : Bool) : BaseChange.chartOpen K R ρ 2 ≤
    BaseChange.infinityOpen K R ρ b := by
  rw [← BaseChange.quotientChart_range]
  intro p hp
  obtain ⟨q, rfl⟩ := hp
  change q ∈ BaseChange.quotientChart K R ρ ⁻¹ᵁ
    BaseChange.chartOpen K R ρ (ProjectiveNodeComponents.activeIndex b)
  rw [BaseChange.quotientChart_preimage_standard]
  cases b
  · change q ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (innerX R))
    rw [NonzeroProjectiveLine.basicOpen_of_unit (central_coordinates_units K R ρ a ha).1]
    trivial
  · change q ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (outerY R))
    rw [NonzeroProjectiveLine.basicOpen_of_unit (central_coordinates_units K R ρ a ha).2]
    trivial

include ha in
theorem twoCharts_cover : BaseChange.infinityOpen K R ρ false ⊔
    BaseChange.infinityOpen K R ρ true = ⊤ := by
  apply top_unique
  rw [← BaseChange.chartOpens_cover K R ρ]
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right
  · exact (z_le_infinity K R ρ a ha false).trans le_sup_left

def twoChartCover : (BaseChange.Fibre K R ρ).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => Spec (CommRingCat.of (Polynomial R)))
    (BaseChange.polynomialChart K R ρ) (by
      intro x
      have h : x ∈ BaseChange.infinityOpen K R ρ false ⊔
          BaseChange.infinityOpen K R ρ true := by rw [twoCharts_cover K R ρ a ha]; trivial
      rcases h with h | h
      · rw [← BaseChange.polynomialChart_range] at h
        exact ⟨false, h⟩
      · rw [← BaseChange.polynomialChart_range] at h
        exact ⟨true, h⟩) (by intro b; infer_instance)

include ha in
theorem polynomialChart_preimage_other (b : Bool) : BaseChange.polynomialChart K R ρ b ⁻¹ᵁ
    BaseChange.infinityOpen K R ρ (!b) = PrimeSpectrum.basicOpen (X : Polynomial R) := by
  change BaseChange.polynomialChart K R ρ b ⁻¹ᵁ BaseChange.chartOpen K R ρ
    (ProjectiveNodeComponents.activeIndex (!b)) = _
  rw [BaseChange.polynomialChart_preimage_standard]
  have hu : IsUnit (C (BaseChange.scalarValue K R ρ) : Polynomial R) := by
    rw [← ha]
    exact a.isUnit.map Polynomial.C
  cases b <;> change PrimeSpectrum.basicOpen
      (C (BaseChange.scalarValue K R ρ) * X ^ 2 : Polynomial R) = _ <;>
    rw [PrimeSpectrum.basicOpen_mul, NonzeroProjectiveLine.basicOpen_of_unit hu,
      top_inf_eq, PrimeSpectrum.basicOpen_pow _ 2 (by decide)]

def flipAlgHom : LaurentPolynomial R →ₐ[R] LaurentPolynomial R where
  __ := flipRing R a
  commutes' r := flip_C R a r

include ha in
theorem central_flip : (flipAlgHom R a).comp
    (WP.AlgebraicGeometry.UniversalCohomology.centralAlgHom K R ρ true) =
      WP.AlgebraicGeometry.UniversalCohomology.centralAlgHom K R ρ false := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.coe_ringHom_injective
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change (flipAlgHom R a).comp
          (WP.AlgebraicGeometry.UniversalCohomology.centralAlgHom K R ρ true)
            (algebraMap R (BaseChange.AffineQuotient K R ρ) r) =
        WP.AlgebraicGeometry.UniversalCohomology.centralAlgHom K R ρ false
          (algebraMap R (BaseChange.AffineQuotient K R ρ) r)
      rw [AlgHom.commutes, AlgHom.commutes]
    · change flipRing R a
        (WP.AlgebraicGeometry.UniversalCohomology.centralRingMap K R ρ true
          (Ideal.Quotient.mk _ (innerX R))) =
        WP.AlgebraicGeometry.UniversalCohomology.centralRingMap K R ρ false
          (Ideal.Quotient.mk _ (innerX R))
      rw [WP.AlgebraicGeometry.UniversalCohomology.centralRingMap_x,
        WP.AlgebraicGeometry.UniversalCohomology.centralRingMap_x]
      change flipRing R a
        (LaurentPolynomial.C (BaseChange.scalarValue K R ρ) * LaurentPolynomial.T 1) = _
      rw [map_mul, flip_C, flip_T,
        show LaurentPolynomial.C (BaseChange.scalarValue K R ρ) =
          LaurentPolynomial.C (a : R) from congrArg LaurentPolynomial.C ha.symm,
        ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
      rfl
  · change flipRing R a
      (WP.AlgebraicGeometry.UniversalCohomology.centralRingMap K R ρ true
        (Ideal.Quotient.mk _ (outerY R))) =
      WP.AlgebraicGeometry.UniversalCohomology.centralRingMap K R ρ false
        (Ideal.Quotient.mk _ (outerY R))
    rw [WP.AlgebraicGeometry.UniversalCohomology.centralRingMap_y,
      WP.AlgebraicGeometry.UniversalCohomology.centralRingMap_y]
    change flipRing R a (LaurentPolynomial.T (-1)) =
      LaurentPolynomial.C (BaseChange.scalarValue K R ρ) * LaurentPolynomial.T 1
    rw [flip_T_neg, ha]

include ha in
@[reassoc] theorem central_flip_scheme : (flipIso R a).hom ≫
    WP.AlgebraicGeometry.UniversalCohomology.centralMorphism K R ρ true =
      WP.AlgebraicGeometry.UniversalCohomology.centralMorphism K R ρ false := by
  rw [← WP.AlgebraicGeometry.UniversalCohomology.centralRingMap_Spec,
    ← WP.AlgebraicGeometry.UniversalCohomology.centralRingMap_Spec]
  change Spec.map (CommRingCat.ofHom (flipRing R a)) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  exact congrArg (fun f : BaseChange.AffineQuotient K R ρ →ₐ[R] LaurentPolynomial R =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) (central_flip K R ρ a ha)

def conicLeg (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
    Spec (CommRingCat.of (Polynomial R)) :=
  if b then (flipIso R a).hom ≫ ActualOverlaps.laurentToPolynomial R
  else ActualOverlaps.laurentToPolynomial R

scoped instance conicLeg_open (b : Bool) : IsOpenImmersion (conicLeg R a b) := by
  cases b
  · change IsOpenImmersion (ActualOverlaps.laurentToPolynomial R)
    infer_instance
  · change IsOpenImmersion ((flipIso R a).hom ≫ ActualOverlaps.laurentToPolynomial R)
    infer_instance
open scoped WP.Geometry.UnitConicP1

theorem conicLeg_range (b : Bool) : (conicLeg R a b).opensRange =
    PrimeSpectrum.basicOpen (X : Polynomial R) := by
  cases b
  · exact ActualOverlaps.laurentToPolynomial_range R
  · change ((flipIso R a).hom ≫ ActualOverlaps.laurentToPolynomial R).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact ActualOverlaps.laurentToPolynomial_range R

include ha in
theorem conicLeg_square : conicLeg R a false ≫ BaseChange.polynomialChart K R ρ false =
    conicLeg R a true ≫ BaseChange.polynomialChart K R ρ true := by
  change ActualOverlaps.laurentChart K R ρ false =
    ((flipIso R a).hom ≫ ActualOverlaps.laurentToPolynomial R) ≫
      BaseChange.polynomialChart K R ρ true
  rw [Category.assoc]
  change ActualOverlaps.laurentChart K R ρ false =
    (flipIso R a).hom ≫ ActualOverlaps.laurentChart K R ρ true
  rw [← WP.AlgebraicGeometry.UniversalCohomology.centralRestriction_chart,
    ← WP.AlgebraicGeometry.UniversalCohomology.centralRestriction_chart,
    ← WP.AlgebraicGeometry.UniversalCohomology.centralMorphism_eq,
    ← WP.AlgebraicGeometry.UniversalCohomology.centralMorphism_eq,
    ← Category.assoc, central_flip_scheme K R ρ a ha]

include ha in
theorem conicOverlap_isPullback : IsPullback (conicLeg R a true) (conicLeg R a false)
    (BaseChange.polynomialChart K R ρ true) (BaseChange.polynomialChart K R ρ false) := by
  apply IsOpenImmersion.isPullback
  · exact conicLeg_square K R ρ a ha
  · rw [conicLeg_range, BaseChange.polynomialChart_range]
    exact polynomialChart_preimage_other K R ρ a ha false

theorem conicLeg_false : conicLeg R a false = RelativeP1.overlapMorphism R true := by
  rw [RelativeP1.overlapMorphism, RelativeP1.positive_overlap]
  rfl

theorem conicLeg_scale : conicLeg R a true ≫ (scaleIso R a).hom =
    RelativeP1.overlapMorphism R false := by
  change (Spec.map (CommRingCat.ofHom (flipRing R a)) ≫
    Spec.map (CommRingCat.ofHom Polynomial.toLaurent)) ≫
      Spec.map (CommRingCat.ofHom (scale R a).toRingHom) = _
  rw [RelativeP1.overlapMorphism, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change flipRing R a (Polynomial.toLaurent (scale R a (C r))) = _
    have hc : scale R a (C r) = C r := (scale R a).commutes r
    rw [hc, Polynomial.toLaurent_C, flip_C]
    exact (RelativeP1.overlapRingMap_C R false r).symm
  · change flipRing R a (Polynomial.toLaurent (scale R a X)) = _
    rw [scale_X, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      map_mul, flip_C, flip_T, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    exact (RelativeP1.overlapRingMap_X R false).symm

theorem lineOverlap_scale_inv : RelativeP1.overlapMorphism R false ≫ (scaleIso R a).inv =
    conicLeg R a true := by
  rw [← conicLeg_scale R a, Category.assoc, Iso.hom_inv_id, Category.comp_id]

def conicLocal (b : Bool) : Spec (CommRingCat.of (Polynomial R)) ⟶ RelativeP1.Line K R ρ :=
  if b then (scaleIso R a).hom ≫ RelativeP1.polynomialChart K R ρ false
  else RelativeP1.polynomialChart K R ρ true

def lineLocal (b : Bool) : Spec (CommRingCat.of (Polynomial R)) ⟶ BaseChange.Fibre K R ρ :=
  if b then BaseChange.polynomialChart K R ρ false
  else (scaleIso R a).inv ≫ BaseChange.polynomialChart K R ρ true

include ha in
theorem conicLocals_compatible : ∀ b₀ b₁ : Bool,
    pullback.fst (BaseChange.polynomialChart K R ρ b₀) (BaseChange.polynomialChart K R ρ b₁) ≫
      conicLocal K R ρ a b₀ = pullback.snd _ _ ≫ conicLocal K R ρ a b₁ := by
  have h : conicLeg R a false ≫ conicLocal K R ρ a false =
      conicLeg R a true ≫ conicLocal K R ρ a true := by
    change conicLeg R a false ≫ RelativeP1.polynomialChart K R ρ true =
      conicLeg R a true ≫ (scaleIso R a).hom ≫ RelativeP1.polynomialChart K R ρ false
    rw [← Category.assoc, conicLeg_scale, conicLeg_false]
    exact (RelativeP1.overlap_square K R ρ).symm
  intro b₀ b₁
  cases b₀ <;> cases b₁
  · have he : pullback.fst (BaseChange.polynomialChart K R ρ false)
        (BaseChange.polynomialChart K R ρ false) = pullback.snd _ _ :=
      (cancel_mono _).mp pullback.condition
    rw [he]
  · exact NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (conicOverlap_isPullback K R ρ a ha).flip h
  · exact NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (conicOverlap_isPullback K R ρ a ha) h.symm
  · have he : pullback.fst (BaseChange.polynomialChart K R ρ true)
        (BaseChange.polynomialChart K R ρ true) = pullback.snd _ _ :=
      (cancel_mono _).mp pullback.condition
    rw [he]

def conicToLine : BaseChange.Fibre K R ρ ⟶ RelativeP1.Line K R ρ :=
  (twoChartCover K R ρ a ha).glueMorphisms (conicLocal K R ρ a)
    (conicLocals_compatible K R ρ a ha)

@[reassoc] theorem polynomialChart_conicToLine (b : Bool) :
    BaseChange.polynomialChart K R ρ b ≫ conicToLine K R ρ a ha = conicLocal K R ρ a b :=
  (twoChartCover K R ρ a ha).ι_glueMorphisms _ _ b

include ha in
theorem lineLocals_compatible : ∀ b₀ b₁ : Bool,
    pullback.fst (RelativeP1.polynomialChart K R ρ b₀) (RelativeP1.polynomialChart K R ρ b₁) ≫
      lineLocal K R ρ a b₀ = pullback.snd _ _ ≫ lineLocal K R ρ a b₁ := by
  have h : RelativeP1.overlapMorphism R false ≫ lineLocal K R ρ a false =
      RelativeP1.overlapMorphism R true ≫ lineLocal K R ρ a true := by
    change RelativeP1.overlapMorphism R false ≫ (scaleIso R a).inv ≫
        BaseChange.polynomialChart K R ρ true =
      RelativeP1.overlapMorphism R true ≫ BaseChange.polynomialChart K R ρ false
    rw [← Category.assoc, lineOverlap_scale_inv, ← conicLeg_false]
    exact (conicLeg_square K R ρ a ha).symm
  intro b₀ b₁
  cases b₀ <;> cases b₁
  · have he : pullback.fst (RelativeP1.polynomialChart K R ρ false)
        (RelativeP1.polynomialChart K R ρ false) = pullback.snd _ _ :=
      (cancel_mono _).mp pullback.condition
    rw [he]
  · exact NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (RelativeP1.overlap_isPullback K R ρ).flip h
  · exact NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (RelativeP1.overlap_isPullback K R ρ) h.symm
  · have he : pullback.fst (RelativeP1.polynomialChart K R ρ true)
        (RelativeP1.polynomialChart K R ρ true) = pullback.snd _ _ :=
      (cancel_mono _).mp pullback.condition
    rw [he]

def lineToConic : RelativeP1.Line K R ρ ⟶ BaseChange.Fibre K R ρ :=
  (RelativeP1.twoChartCover K R ρ).glueMorphisms (lineLocal K R ρ a)
    (lineLocals_compatible K R ρ a ha)

@[reassoc] theorem polynomialChart_lineToConic (b : Bool) :
    RelativeP1.polynomialChart K R ρ b ≫ lineToConic K R ρ a ha = lineLocal K R ρ a b :=
  (RelativeP1.twoChartCover K R ρ).ι_glueMorphisms _ _ b

include ha in
theorem conicToLine_lineToConic : conicToLine K R ρ a ha ≫ lineToConic K R ρ a ha = 𝟙 _ := by
  apply (twoChartCover K R ρ a ha).hom_ext
  intro b
  change Bool at b
  change BaseChange.polynomialChart K R ρ b ≫ _ = BaseChange.polynomialChart K R ρ b ≫ _
  rw [← Category.assoc, polynomialChart_conicToLine]
  cases b
  · change RelativeP1.polynomialChart K R ρ true ≫ _ = _
    rw [polynomialChart_lineToConic, Category.comp_id]
    rfl
  · change ((scaleIso R a).hom ≫ RelativeP1.polynomialChart K R ρ false) ≫ _ = _
    rw [Category.assoc, polynomialChart_lineToConic]
    change (scaleIso R a).hom ≫ (scaleIso R a).inv ≫ BaseChange.polynomialChart K R ρ true = _
    rw [Iso.hom_inv_id_assoc, Category.comp_id]

include ha in
theorem lineToConic_conicToLine : lineToConic K R ρ a ha ≫ conicToLine K R ρ a ha = 𝟙 _ := by
  apply (RelativeP1.twoChartCover K R ρ).hom_ext
  intro b
  change Bool at b
  change RelativeP1.polynomialChart K R ρ b ≫ _ = RelativeP1.polynomialChart K R ρ b ≫ _
  rw [← Category.assoc, polynomialChart_lineToConic]
  cases b
  · change ((scaleIso R a).inv ≫ BaseChange.polynomialChart K R ρ true) ≫ _ = _
    rw [Category.assoc, polynomialChart_conicToLine]
    change (scaleIso R a).inv ≫ (scaleIso R a).hom ≫ RelativeP1.polynomialChart K R ρ false = _
    rw [Iso.inv_hom_id_assoc, Category.comp_id]
  · change BaseChange.polynomialChart K R ρ false ≫ _ = _
    rw [polynomialChart_conicToLine, Category.comp_id]
    rfl

/-- An actual whole-scheme isomorphism for all unit parameters over all commutative base rings. -/
def conicIso : BaseChange.Fibre K R ρ ≅ RelativeP1.Line K R ρ :=
  ⟨conicToLine K R ρ a ha, lineToConic K R ρ a ha,
    conicToLine_lineToConic K R ρ a ha, lineToConic_conicToLine K R ρ a ha⟩

@[reassoc] theorem conicIso_inv_ground : (conicIso K R ρ a ha).inv ≫
    BaseChange.structureMorphism K R ρ = RelativeP1.toBase K R ρ := by
  apply (RelativeP1.twoChartCover K R ρ).hom_ext
  intro b
  change Bool at b
  change RelativeP1.polynomialChart K R ρ b ≫ _ = RelativeP1.polynomialChart K R ρ b ≫ _
  change RelativeP1.polynomialChart K R ρ b ≫ lineToConic K R ρ a ha ≫
    BaseChange.structureMorphism K R ρ = _
  rw [← Category.assoc, polynomialChart_lineToConic, RelativeP1.polynomialChart_ground]
  cases b
  · change ((scaleIso R a).inv ≫ BaseChange.polynomialChart K R ρ true) ≫ _ = _
    rw [Category.assoc, BaseChange.polynomialChart_ground, scale_inv_ground]
  · exact BaseChange.polynomialChart_ground K R ρ false

@[reassoc] theorem conicIso_hom_ground : (conicIso K R ρ a ha).hom ≫ RelativeP1.toBase K R ρ =
    BaseChange.structureMorphism K R ρ := by
  rw [← conicIso_inv_ground K R ρ a ha, Iso.hom_inv_id_assoc]

end WP.Geometry.UnitConicP1
