import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionCoefficientChange

/-! The two actual gluing opens of a node expansion are Cartesian under coefficient change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open NodeTensor

universe u
variable {B C : Type u} [CommRing B] [CommRing C]

private def laurentVariableUnit : (LaurentPolynomial C)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; rfl
  inv_val := by rw [← LaurentPolynomial.T_add]; rfl

/-- The transition-ring map sends each literal Laurent variable to itself. -/
def overlapCoefficientChange (f : B →+* C) : LaurentPolynomial B →+* LaurentPolynomial C :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f) laurentVariableUnit

@[simp] theorem overlapCoefficientChange_C (f : B →+* C) (b : B) :
    overlapCoefficientChange f (LaurentPolynomial.C b) = LaurentPolynomial.C (f b) :=
  LaurentPolynomial.eval₂_C _ _ _

@[simp] theorem overlapCoefficientChange_T_one (f : B →+* C) :
    overlapCoefficientChange f (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 := by
  rw [overlapCoefficientChange, LaurentPolynomial.eval₂_T, zpow_one]
  rfl

@[simp] theorem overlapCoefficientChange_T_neg_one (f : B →+* C) :
    overlapCoefficientChange f (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-1) := by
  rw [overlapCoefficientChange, LaurentPolynomial.eval₂_T, zpow_neg_one]
  rfl

private abbrev XCoord (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (innerX B)
private abbrev YCoord (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (outerY B)

private theorem overlap_x (a : B) (right : Bool) :
    overlapMap a right (XCoord a) =
      if right then LaurentPolynomial.C a * LaurentPolynomial.T 1 else LaurentPolynomial.T 1 := by
  cases right
  · simp [overlapMap, leftOverlap, NodeLaurent.xValue]
  · change Polynomial.aevalAeval (LaurentPolynomial.C a * LaurentPolynomial.T 1)
      (LaurentPolynomial.T (-1)) (innerX B) = _
    exact Polynomial.aevalAeval_X _ _

private theorem overlap_y (a : B) (right : Bool) :
    overlapMap a right (YCoord a) =
      if right then LaurentPolynomial.T (-1) else LaurentPolynomial.C a * LaurentPolynomial.T (-1) := by
  cases right
  · simp [overlapMap, leftOverlap, NodeLaurent.yValue]
  · change Polynomial.aevalAeval (LaurentPolynomial.C a * LaurentPolynomial.T 1)
      (LaurentPolynomial.T (-1)) (outerY B) = _
    exact Polynomial.aevalAeval_Y _ _

/-- Restriction along the actual exceptional overlap commutes with changing coefficients. -/
theorem overlapMap_coefficientChange (f : B →+* C) (a : B) (right : Bool) :
    (overlapMap (f a) right).toRingHom.comp (coefficientChange f a) =
      (overlapCoefficientChange f).comp (overlapMap a right).toRingHom := by
  apply coordinateRingHom_ext (D := LaurentPolynomial C) a
  · intro b
    change overlapMap (f a) right (coefficientChange f a (coefficientHom a b)) =
      overlapCoefficientChange f (overlapMap a right (coefficientHom a b))
    rw [coefficientChange_coeff, coefficientHom_eq_algebraMap, coefficientHom_eq_algebraMap,
      AlgHom.commutes, AlgHom.commutes]
    exact (overlapCoefficientChange_C f b).symm
  · change overlapMap (f a) right (coefficientChange f a (XCoord a)) =
      overlapCoefficientChange f (overlapMap a right (XCoord a))
    rw [coefficientChange_x, overlap_x, overlap_x]
    cases right <;> simp
  · change overlapMap (f a) right (coefficientChange f a (YCoord a)) =
      overlapCoefficientChange f (overlapMap a right (YCoord a))
    rw [coefficientChange_y, overlap_y, overlap_y]
    cases right <;> simp

private theorem coefficientChange_branchCoordinate (f : B →+* C) (a : B) (right : Bool) :
    coefficientChange f a (branchCoordinate a right) = branchCoordinate (f a) right := by
  cases right
  · exact coefficientChange_x f a
  · exact coefficientChange_y f a

/-- The actual scheme open immersion used in the gluing diagram. -/
def overlapToNodalChart (a : B) (right : Bool) :
    Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec (CommRingCat.of (CoordinateRing B a)) :=
  Spec.map (CommRingCat.ofHom (overlapMap a right).toRingHom)

private theorem overlapToNodalChart_factor (a : B) (right : Bool) :
    overlapToNodalChart a right = Spec.map (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing B a) (BranchLocalization a right))) := by
  rw [overlapToNodalChart, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (branchLocalizationIso_toAlgHom_comp a right).symm)

instance (a : B) (right : Bool) : IsOpenImmersion (overlapToNodalChart a right) := by
  rw [overlapToNodalChart_factor]
  let : IsIso (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom) :=
    (branchLocalizationIso a right).toRingEquiv.toCommRingCatIso.isIso_hom
  infer_instance

private theorem overlapToNodalChart_range (a : B) (right : Bool) :
    (overlapToNodalChart a right).opensRange = PrimeSpectrum.basicOpen (branchCoordinate a right) := by
  let A := CommRingCat.of (CoordinateRing B a)
  let c : A := branchCoordinate a right
  let j := Spec.map (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom)
  let k : Spec (CommRingCat.of (Localization.Away c)) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away c)))
  let : IsIso j := by
    let : IsIso (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom) :=
      (branchLocalizationIso a right).toRingEquiv.toCommRingCatIso.isIso_hom
    dsimp only [j]
    infer_instance
  have h : (overlapToNodalChart a right).opensRange = (j ≫ k).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun m : Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec A => Set.range m)
      (overlapToNodalChart_factor a right)
  exact h.trans ((Scheme.Hom.opensRange_comp_of_isIso j k).trans
    (Scheme.Hom.opensRange_localizationAway (R := A) c))

/-- The map on each actual gluing open is the Cartesian restriction of the nodal-chart map. -/
theorem overlapCoefficientChange_isPullback (f : B →+* C) (a : B) (right : Bool) :
    IsPullback (Spec.map (CommRingCat.ofHom (overlapCoefficientChange f)))
      (overlapToNodalChart (f a) right) (overlapToNodalChart a right)
      (Spec.map (CommRingCat.ofHom (coefficientChange f a))) := by
  apply IsOpenImmersion.isPullback
  · rw [overlapToNodalChart, overlapToNodalChart, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (overlapMap_coefficientChange f a right)
  · rw [overlapToNodalChart_range, overlapToNodalChart_range]
    erw [SpecMap_preimage_basicOpen]
    exact congrArg (fun x : CoordinateRing C (f a) => PrimeSpectrum.basicOpen x)
      (coefficientChange_branchCoordinate f a right)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
