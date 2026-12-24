import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangeLaurentOverlaps
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeLaurentCoordinates
import Papers.WP.Proof.Geometry.Node.NonzeroLaurentTransition
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting

/-! Actual central restrictions on the same arbitrary-ring pullback.
The common homogeneous-localization chart proves the inverse-coordinate equation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Polynomial AlgebraicGeometry HomogeneousLocalization CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.NodeAlgebra WP.AlgebraicGeometry.UniversalSmoothing
open scoped Polynomial.Bivariate WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps WP.Geometry.ProjectiveSmoothing
  WP.Geometry.ProjectiveZeroFiber
namespace WP.AlgebraicGeometry.UniversalCohomology
universe u
variable (K R : Type u) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

def centralMorphism (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
    Spec (CommRingCat.of (BaseChange.AffineQuotient K R ρ)) :=
  ActualOverlaps.laurentToZ K R ρ b ≫ (BaseChange.zChartQuotientIso K R ρ).hom

def centralRingMap (b : Bool) : BaseChange.AffineQuotient K R ρ →+* LaurentPolynomial R :=
  (Spec.preimage (centralMorphism K R ρ b)).hom

@[reassoc] theorem centralRingMap_Spec (b : Bool) :
    Spec.map (CommRingCat.ofHom (centralRingMap K R ρ b)) = centralMorphism K R ρ b :=
  Spec.map_preimage _

def planeRingMap (b : Bool) : K[X][Y] →+* LaurentPolynomial R :=
  (Spec.preimage (ActualOverlaps.laurentToZ K R ρ b ≫ BaseChange.zToPlane K R ρ)).hom

@[reassoc] theorem planeRingMap_Spec (b : Bool) :
    Spec.map (CommRingCat.ofHom (planeRingMap K R ρ b)) =
      ActualOverlaps.laurentToZ K R ρ b ≫ BaseChange.zToPlane K R ρ := Spec.map_preimage _

def infinityAwayLift (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
    Spec (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K
      (ProjectiveNodeComponents.activeIndex b))) :=
  ActualOverlaps.laurentToPolynomial R ≫
    Spec.map (CommRingCat.ofHom (BaseChange.coefficientEvaluation K R ρ)) ≫
      Spec.map (CommRingCat.ofHom (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom)

def zAwayLift (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
    Spec (CommRingCat.of (ProjectiveSmoothing.ChartRing K)) :=
  ActualOverlaps.laurentToZ K R ρ b ≫ BaseChange.zToPlane K R ρ ≫
    Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom)

theorem awayLifts_square (b : Bool) : infinityAwayLift K R ρ b ≫
    Proj.awayι (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K (ProjectiveNodeComponents.activeIndex b))
      (ProjectiveSmoothing.variableClass_degree_one K _) Nat.zero_lt_one =
    zAwayLift K R ρ b ≫ Proj.awayι (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K 2)
      (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one := by
  change ActualOverlaps.laurentToPolynomial R ≫
    (Spec.map (CommRingCat.ofHom (BaseChange.coefficientEvaluation K R ρ)) ≫
      ProjectiveZeroFiber.familyInfinityEmbedding K b) =
    ActualOverlaps.laurentToZ K R ρ b ≫ BaseChange.zToPlane K R ρ ≫
      ProjectiveZeroFiber.familyZEmbedding K
  rw [← BaseChange.polynomialChart_total, ← Category.assoc]
  exact (ActualOverlaps.laurentToZ_total K R ρ b).symm

def productLift (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
    Spec (CommRingCat.of (NonzeroProjectiveLine.productChartRing K b)) :=
  pullback.lift (infinityAwayLift K R ρ b) (zAwayLift K R ρ b) (awayLifts_square K R ρ b) ≫
    (Proj.pullbackAwayιIso (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass_degree_one K (ProjectiveNodeComponents.activeIndex b))
      Nat.zero_lt_one (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one rfl).hom

@[reassoc] theorem productLift_infinity (b : Bool) : productLift K R ρ b ≫
    Spec.map (CommRingCat.ofHom (NonzeroProjectiveLine.productFromInfinity K b)) =
      infinityAwayLift K R ρ b := by
  simp only [productLift, Category.assoc, NonzeroProjectiveLine.productFromInfinity,
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]

@[reassoc] theorem productLift_z (b : Bool) : productLift K R ρ b ≫
    Spec.map (CommRingCat.ofHom (NonzeroProjectiveLine.productFromZ K b)) =
      zAwayLift K R ρ b := by
  simp only [productLift, Category.assoc, NonzeroProjectiveLine.productFromZ,
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]

def productRingMap (b : Bool) : NonzeroProjectiveLine.productChartRing K b →+*
    LaurentPolynomial R := (Spec.preimage (productLift K R ρ b)).hom

theorem productRingMap_infinity (b : Bool) (s : ProjectiveZeroFiber.FamilyChartRing K
    (ProjectiveNodeComponents.activeIndex b)) : productRingMap K R ρ b
      (NonzeroProjectiveLine.productFromInfinity K b s) = Polynomial.toLaurent
        (BaseChange.coefficientEvaluation K R ρ
          (ProjectiveZeroFiber.familyInfinityEquiv K b s)) := by
  have h := productLift_infinity K R ρ b
  rw [← Spec.map_preimage (productLift K R ρ b), infinityAwayLift,
    ActualOverlaps.laurentToPolynomial, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) s

theorem productRingMap_z (b : Bool) (s : ProjectiveSmoothing.ChartRing K) :
    productRingMap K R ρ b (NonzeroProjectiveLine.productFromZ K b s) =
      planeRingMap K R ρ b (ProjectiveSmoothing.chartAffineEquiv K s) := by
  have h := productLift_z K R ρ b
  rw [← Spec.map_preimage (productLift K R ρ b), zAwayLift,
    ← planeRingMap_Spec_assoc, ← Spec.map_comp, ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) s

theorem actual_coordinate_inverse (b : Bool) :
    LaurentPolynomial.T 1 * planeRingMap K R ρ b
      (if b then outerY K else innerX K) = 1 := by
  have h := congrArg (productRingMap K R ρ b)
    (NonzeroProjectiveLine.product_inverse_coordinates K b)
  rw [map_mul, map_one, productRingMap_infinity, productRingMap_z,
    ProjectiveZeroFiber.familyInfinityEquiv_z] at h
  have hx : BaseChange.coefficientEvaluation K R ρ (X : Polynomial (Polynomial K)) = X :=
    Polynomial.map_X _
  rw [hx, Polynomial.toLaurent_X] at h
  cases b
  · simpa [ProjectiveNodeComponents.activeIndex, ProjectiveSmoothing.chartAffineEquiv_x] using h
  · simpa [ProjectiveNodeComponents.activeIndex, ProjectiveSmoothing.chartAffineEquiv_y] using h

theorem planeRingMap_parameter (b : Bool) :
    (planeRingMap K R ρ b).comp (NodeSmoothing.parameterMap K).toRingHom =
      (algebraMap R (LaurentPolynomial R)).comp ρ := by
  have h := congrArg (fun f => ActualOverlaps.laurentToZ K R ρ b ≫ f)
    (BaseChange.zChart_isPullback K R ρ).w
  simp only [Category.assoc] at h
  rw [ActualOverlaps.laurentToZ_ground_assoc, NodeSmoothing.smoothingMorphism,
    BaseChange.fieldPoint, ← planeRingMap_Spec_assoc, ← Spec.map_comp, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem planeRingMap_relation (b : Bool) :
    planeRingMap K R ρ b (innerX K) * planeRingMap K R ρ b (outerY K) =
      LaurentPolynomial.C (BaseChange.scalarValue K R ρ) := by
  have h := RingHom.congr_fun (planeRingMap_parameter K R ρ b) X
  change planeRingMap K R ρ b (NodeSmoothing.parameterMap K X) =
    LaurentPolynomial.C (BaseChange.scalarValue K R ρ) at h
  rw [NodeSmoothing.parameterMap_X, map_mul] at h
  exact h

theorem planeRingMap_active (b : Bool) :
    planeRingMap K R ρ b (if b then outerY K else innerX K) =
      LaurentPolynomial.T (-1) := by
  have h := actual_coordinate_inverse K R ρ b
  have hu : (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  calc
    _ = 1 * planeRingMap K R ρ b (if b then outerY K else innerX K) := (one_mul _).symm
    _ = (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) *
        planeRingMap K R ρ b (if b then outerY K else innerX K) := by rw [hu]
    _ = _ := by rw [mul_assoc, h, mul_one]

private theorem mul_Tneg_solve (z c : LaurentPolynomial R)
    (h : z * LaurentPolynomial.T (-1) = c) : z = c * LaurentPolynomial.T 1 := by
  have hu : (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  calc
    z = z * (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by rw [hu, mul_one]
    _ = c * LaurentPolynomial.T 1 := by rw [← mul_assoc, h]

theorem planeRingMap_x (b : Bool) : planeRingMap K R ρ b (innerX K) =
    if b then LaurentPolynomial.C (BaseChange.scalarValue K R ρ) * LaurentPolynomial.T 1
    else LaurentPolynomial.T (-1) := by
  cases b with
  | false => exact planeRingMap_active K R ρ false
  | true =>
    have hy : planeRingMap K R ρ true (outerY K) = LaurentPolynomial.T (-1) :=
      planeRingMap_active K R ρ true
    have h := planeRingMap_relation K R ρ true
    rw [hy] at h
    exact mul_Tneg_solve R _ _ h

theorem planeRingMap_y (b : Bool) : planeRingMap K R ρ b (outerY K) =
    if b then LaurentPolynomial.T (-1)
    else LaurentPolynomial.C (BaseChange.scalarValue K R ρ) * LaurentPolynomial.T 1 := by
  cases b with
  | true => exact planeRingMap_active K R ρ true
  | false =>
    have hx : planeRingMap K R ρ false (innerX K) = LaurentPolynomial.T (-1) :=
      planeRingMap_active K R ρ false
    have h := planeRingMap_relation K R ρ false
    rw [hx, mul_comm] at h
    exact mul_Tneg_solve R _ _ h

@[reassoc] theorem centralMorphism_ground (b : Bool) : centralMorphism K R ρ b ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (BaseChange.AffineQuotient K R ρ))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R))) := by
  rw [← BaseChange.zChartQuotientIso_inv_ground, centralMorphism,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact ActualOverlaps.laurentToZ_ground K R ρ b

theorem centralRingMap_ground (b : Bool) (r : R) :
    centralRingMap K R ρ b (algebraMap R (BaseChange.AffineQuotient K R ρ) r) =
      LaurentPolynomial.C r := by
  have h := centralMorphism_ground K R ρ b
  rw [← centralRingMap_Spec_assoc, ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) r

theorem centralRingMap_comp_plane (b : Bool) :
    (centralRingMap K R ρ b).comp (BaseChange.affineQuotientMap K R ρ) =
      planeRingMap K R ρ b := by
  have h : Spec.map (CommRingCat.ofHom
      ((centralRingMap K R ρ b).comp (BaseChange.affineQuotientMap K R ρ))) =
      Spec.map (CommRingCat.ofHom (planeRingMap K R ρ b)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, centralRingMap_Spec, planeRingMap_Spec]
    rw [← BaseChange.zChartQuotientIso_inv_plane, centralMorphism,
      Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

def centralAlgHom (b : Bool) : BaseChange.AffineQuotient K R ρ →ₐ[R] LaurentPolynomial R where
  __ := centralRingMap K R ρ b
  commutes' r := centralRingMap_ground K R ρ b r

theorem centralRingMap_x (b : Bool) : centralRingMap K R ρ b
    (Ideal.Quotient.mk (NodeTensor.equationIdeal R (BaseChange.scalarValue K R ρ)) (innerX R)) =
      if b then LaurentPolynomial.C (BaseChange.scalarValue K R ρ) * LaurentPolynomial.T 1
      else LaurentPolynomial.T (-1) := by
  have h := RingHom.congr_fun (centralRingMap_comp_plane K R ρ b) (innerX K)
  change centralRingMap K R ρ b (BaseChange.affineQuotientMap K R ρ (innerX K)) =
    planeRingMap K R ρ b (innerX K) at h
  rw [BaseChange.affineQuotientMap_inner] at h
  exact h.trans (planeRingMap_x K R ρ b)

theorem centralRingMap_y (b : Bool) : centralRingMap K R ρ b
    (Ideal.Quotient.mk (NodeTensor.equationIdeal R (BaseChange.scalarValue K R ρ)) (outerY R)) =
      if b then LaurentPolynomial.T (-1)
      else LaurentPolynomial.C (BaseChange.scalarValue K R ρ) * LaurentPolynomial.T 1 := by
  have h := RingHom.congr_fun (centralRingMap_comp_plane K R ρ b) (outerY K)
  change centralRingMap K R ρ b (BaseChange.affineQuotientMap K R ρ (outerY K)) =
    planeRingMap K R ρ b (outerY K) at h
  rw [BaseChange.affineQuotientMap_outer] at h
  exact h.trans (planeRingMap_y K R ρ b)

/-- The infinity parameter is `u=Z/X` or `Z/Y`, hence inversion of the node-axis parameter. -/
def infinityNodeMap (a : R) (b : Bool) : NodeLaurent.NodeRing R a →ₐ[R] LaurentPolynomial R :=
  LaurentPolynomial.invert.toAlgHom.comp (NodeLaurent.coordinateMap R a b)

theorem centralAlgHom_eq (b : Bool) : centralAlgHom K R ρ b =
    infinityNodeMap R (BaseChange.scalarValue K R ρ) b := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.coe_ringHom_injective
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change centralAlgHom K R ρ b
          (algebraMap R (BaseChange.AffineQuotient K R ρ) r) =
        infinityNodeMap R (BaseChange.scalarValue K R ρ) b
          (algebraMap R (BaseChange.AffineQuotient K R ρ) r)
      rw [AlgHom.commutes, AlgHom.commutes]
    · change centralRingMap K R ρ b
        (Ideal.Quotient.mk _ (innerX R)) =
          LaurentPolynomial.invert (NodeLaurent.coordinateMap R
            (BaseChange.scalarValue K R ρ) b (Ideal.Quotient.mk _ (innerX R)))
      rw [centralRingMap_x, NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_inner]
      cases b <;> simp [NodeLaurent.xValue]
  · change centralRingMap K R ρ b (Ideal.Quotient.mk _ (outerY R)) =
      LaurentPolynomial.invert (NodeLaurent.coordinateMap R
        (BaseChange.scalarValue K R ρ) b (Ideal.Quotient.mk _ (outerY R)))
    rw [centralRingMap_y, NodeLaurent.coordinateMap_mk, NodeLaurent.planeMap_outer]
    cases b <;> simp [NodeLaurent.yValue]

theorem centralMorphism_eq (b : Bool) : centralMorphism K R ρ b =
    Spec.map (CommRingCat.ofHom
      (infinityNodeMap R (BaseChange.scalarValue K R ρ) b).toRingHom) := by
  rw [← centralRingMap_Spec]
  change Spec.map (CommRingCat.ofHom (centralAlgHom K R ρ b).toRingHom) = _
  rw [centralAlgHom_eq]

@[reassoc] theorem centralRestriction_chart (b : Bool) :
    Spec.map (CommRingCat.ofHom
      (infinityNodeMap R (BaseChange.scalarValue K R ρ) b).toRingHom) ≫
        BaseChange.quotientChart K R ρ = ActualOverlaps.laurentChart K R ρ b := by
  rw [← centralMorphism_eq, centralMorphism, BaseChange.quotientChart,
    Category.assoc, Iso.hom_inv_id_assoc, ActualOverlaps.laurentToZ_fac]

theorem centralRestriction_open (b : Bool) : IsOpenImmersion
    (Spec.map (CommRingCat.ofHom
      (infinityNodeMap R (BaseChange.scalarValue K R ρ) b).toRingHom)) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (infinityNodeMap R (BaseChange.scalarValue K R ρ) b).toRingHom) ≫
        BaseChange.quotientChart K R ρ) := by
    rw [centralRestriction_chart]
    infer_instance
  exact IsOpenImmersion.of_comp _ (BaseChange.quotientChart K R ρ)

end WP.AlgebraicGeometry.UniversalCohomology
