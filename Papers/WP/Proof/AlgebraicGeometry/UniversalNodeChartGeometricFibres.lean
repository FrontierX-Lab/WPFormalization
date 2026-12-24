import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies

/-! The actual fibres of an affine nodal chart over arbitrary field-valued points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

private def laurentGround (B : Type) [CommRing B] :
    Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B (LaurentPolynomial B)))

private theorem laurentGround_relativeDimension_one (B : Type) [CommRing B] :
    SmoothOfRelativeDimension 1 (laurentGround B) := by
  let j : Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec (CommRingCat.of (Polynomial B)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial B) (LaurentPolynomial B)))
  let g : Spec (CommRingCat.of (Polynomial B)) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B)))
  let : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial B)
  have e : j ≫ g = laurentGround B := by
    dsimp only [j, g, laurentGround]
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun b => Polynomial.toLaurent_C b
  rw [← e]
  exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1)
    j g (ScalarFibreGeometry.polynomialGround_relativeDimension_one B)

private abbrev chartGround {B : Type} [CommRing B] (a : B) :
    Spec (CommRingCat.of (CoordinateRing B a)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (S := CoordinateRing B a) (coefficientHom a))

private def zeroChartAlgebraIso (K : Type) [Field K] :
    CoordinateRing K 0 ≃ₐ[K] NodeAlgebra.CoordinateRing K :=
  Ideal.quotientEquivAlgOfEq K (by simp [equationIdeal, equation, NodeAlgebra.nodeIdeal])

private def zeroChartIso (K : Type) [Field K] : Spec (CommRingCat.of (CoordinateRing K 0)) ≅ NodeModel K :=
  Scheme.Spec.mapIso (zeroChartAlgebraIso K).symm.toRingEquiv.toCommRingCatIso.op

private theorem zeroChartIso_ground (K : Type) [Field K] :
    (zeroChartIso K).inv ≫ chartGround (0 : K) = nodeGround K := by
  let e : CommRingCat.of (CoordinateRing K 0) ⟶ CommRingCat.of (NodeAlgebra.CoordinateRing K) :=
    CommRingCat.ofHom (zeroChartAlgebraIso K).toRingHom
  let p : CommRingCat.of K ⟶ CommRingCat.of (CoordinateRing K 0) := CommRingCat.ofHom (coefficientHom 0)
  let q : CommRingCat.of K ⟶ CommRingCat.of (NodeAlgebra.CoordinateRing K) :=
    CommRingCat.ofHom (algebraMap K (NodeAlgebra.CoordinateRing K))
  have h : p ≫ e = q := CommRingCat.hom_ext (RingHom.ext (zeroChartAlgebraIso K).commutes)
  change Spec.map e ≫ Spec.map p = Spec.map q
  exact (Spec.map_comp p e).symm.trans (congrArg Spec.map h)

private def nonzeroChartIso (K : Type) [Field K] (a : K) (ha : a ≠ 0) :
    Spec (CommRingCat.of (CoordinateRing K a)) ≅ Spec (CommRingCat.of (LaurentPolynomial K)) :=
  Scheme.Spec.mapIso (Hyperbola.quotientLaurentEquiv K a ha).symm.toRingEquiv.toCommRingCatIso.op

private theorem nonzeroChartIso_ground (K : Type) [Field K] (a : K) (ha : a ≠ 0) :
    (nonzeroChartIso K a ha).inv ≫ chartGround a = laurentGround K := by
  let e : CommRingCat.of (CoordinateRing K a) ⟶ CommRingCat.of (LaurentPolynomial K) :=
    CommRingCat.ofHom (Hyperbola.quotientLaurentEquiv K a ha).toRingHom
  let p : CommRingCat.of K ⟶ CommRingCat.of (CoordinateRing K a) := CommRingCat.ofHom (coefficientHom a)
  let q : CommRingCat.of K ⟶ CommRingCat.of (LaurentPolynomial K) :=
    CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))
  have h : p ≫ e = q := CommRingCat.hom_ext (RingHom.ext (Hyperbola.quotientLaurentEquiv K a ha).commutes)
  change Spec.map e ≫ Spec.map p = Spec.map q
  exact (Spec.map_comp p e).symm.trans (congrArg Spec.map h)

/-- Over a field the literal affine node chart has the existing geometric nodality property. -/
theorem chartGround_atWorstNodal (K : Type) [Field K] (a : K) : AtWorstNodal (chartGround a) := by
  by_cases ha : a = 0
  · subst a
    exact atWorstNodal_transport (zeroChartIso K).symm _ (zeroChartIso_ground K) (node_atWorstNodal K)
  · let : SmoothOfRelativeDimension 1 (laurentGround K) := laurentGround_relativeDimension_one K
    exact atWorstNodal_transport (nonzeroChartIso K a ha).symm _ (nonzeroChartIso_ground K a ha)
      (atWorstNodal_of_smooth (laurentGround K))

/-- The actual Cartesian field fibre over any affine coefficient point is at worst nodal. -/
theorem chartGround_fieldFibre_atWorstNodal {B K : Type} [CommRing B] [Field K] (a : B) (f : B →+* K) :
    AtWorstNodal (pullback.snd (chartGround a) (Spec.map (CommRingCat.ofHom f))) := by
  let h := coefficientChange_isPullback f a
  exact atWorstNodal_transport h.isoPullback _ h.isoPullback_hom_snd (chartGround_atWorstNodal K (f a))

end WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
