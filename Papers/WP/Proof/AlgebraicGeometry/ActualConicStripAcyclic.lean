import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentDifferenceFibre

/-! Partial contraction of a conic smoothing onto the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalCohomology
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

local notation "Y" => BaseChange.Fibre K R ρ
local notation "A" => BaseChange.AffineQuotient K R ρ
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ

def nodeY : Polynomial R →+* A :=
  (Polynomial.aeval (Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (outerY R)) :
    Polynomial R →ₐ[R] A).toRingHom

def affineY : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (nodeY K R ρ))

theorem affineY_far : centralMorphism K R ρ true ≫ affineY K R ρ =
    RelativeP1.overlapMorphism R false := by
  rw [← centralRingMap_Spec, affineY, RelativeP1.overlapMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change centralRingMap K R ρ true (nodeY K R ρ (C r)) = overlapRingMap R false (C r)
    simp only [nodeY, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
      centralRingMap_ground, overlapRingMap_C]
  change centralRingMap K R ρ true (nodeY K R ρ X) = overlapRingMap R false X
  simp only [nodeY, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
    centralRingMap_y, overlapRingMap_X]
  rfl

/-- The overlap in any open containing the central chart and the second pole. -/
theorem strip_square {Z : Scheme.{0}} (d : Z ⟶ Y) [IsOpenImmersion d]
    (i : Spec (CommRingCat.of A) ⟶ Z) (j : Spec (CommRingCat.of (Polynomial R)) ⟶ Z)
    [IsOpenImmersion i] (hi : i ≫ d = q) (hj : j ≫ d = W true) :
    IsPullback (centralMorphism K R ρ true) (ActualOverlaps.laurentToPolynomial R) i j := by
  apply IsOpenImmersion.isPullback
  · apply (cancel_mono d).mp
    rw [Category.assoc, Category.assoc, hi, hj, centralMorphism, Category.assoc]
    change _ = _ ≫ (BaseChange.zChartQuotientIso K R ρ).hom ≫
      (BaseChange.zChartQuotientIso K R ρ).inv ≫ BaseChange.zToFibre K R ρ
    rw [Iso.hom_inv_id_assoc]
    exact (ActualOverlaps.laurentIntersection_isPullback K R ρ true).w
  have hd : (W true) ⁻¹ᵁ (q).opensRange =
      (ActualOverlaps.laurentToPolynomial R).opensRange := by
    rw [BaseChange.quotientChart_range, ActualOverlaps.polynomialChart_preimage_z,
      ActualOverlaps.laurentToPolynomial_range]
  apply SetLike.ext'
  ext x
  rw [← hd]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hi, ← hj]
    exact congrArg d hz
  rintro ⟨z, hz⟩
  refine ⟨z, d.isOpenEmbedding.injective ?_⟩
  change (i ≫ d) z = (j ≫ d) x
  rw [hi, hj]
  exact hz

theorem strip_acyclic {Z : Scheme.{0}} (d : Z ⟶ Y) [IsOpenImmersion d]
    (hd : ∀ x, x ∈ Set.range d ↔ x ∈ Set.range (q) ∨ x ∈ Set.range (W true)) :
    FibreAcyclic (d ≫ p) := by
  let i := IsOpenImmersion.lift d (q) (fun x hx => (hd x).mpr (.inl hx))
  let j := IsOpenImmersion.lift d (W true) (fun x hx => (hd x).mpr (.inr hx))
  have hi : i ≫ d = q := IsOpenImmersion.lift_fac _ _ _
  have hj : j ≫ d = W true := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion i := by
    have : IsOpenImmersion (i ≫ d) := by rw [hi]; infer_instance
    exact IsOpenImmersion.of_comp i d
  have : IsOpenImmersion j := by
    have : IsOpenImmersion (j ≫ d) := by rw [hj]; infer_instance
    exact IsOpenImmersion.of_comp j d
  refine acyclic_union _ i j (affine_acyclic _) (affine_acyclic _) ?_ _ _
    (strip_square K R ρ d i j hi hj) ?_
  · intro x
    rcases (hd (d x)).mp ⟨x, rfl⟩ with ⟨z, hz⟩ | ⟨z, hz⟩
    · left
      refine ⟨z, d.isOpenEmbedding.injective ?_⟩
      change (i ≫ d) z = d x
      rw [hi, hz]
    right
    refine ⟨z, d.isOpenEmbedding.injective ?_⟩
    change (j ≫ d) z = d x
    rw [hj, hz]
  refine laurent_difference _ _ (affineY K R ρ) (𝟙 _) (affineY_far K R ρ) ?_
  rw [Category.comp_id, ActualOverlaps.laurentToPolynomial, overlapMorphism, positive_overlap]

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
