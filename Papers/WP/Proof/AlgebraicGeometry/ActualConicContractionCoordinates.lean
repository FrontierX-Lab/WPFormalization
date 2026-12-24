import Papers.WP.Proof.Geometry.RelativeProjectiveLineCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalFiveComponentCriterion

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

/-- Projection onto x in the chart xy = a. -/
def nodeX : Polynomial R →+* A :=
  (Polynomial.aeval (Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (innerX R)) :
    Polynomial R →ₐ[R] A).toRingHom

def affineX : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (nodeX K R ρ))

def tailX : Spec (CommRingCat.of (Polynomial R)) ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (C a * X) : Polynomial R →ₐ[R] Polynomial R).toRingHom)

theorem affineX_base : affineX K R ρ ≫ Spec.map (CommRingCat.ofHom
    (algebraMap R (Polynomial R))) = q ≫ p := by
  rw [BaseChange.quotientChart_ground, affineX, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun r => (Polynomial.aeval _ : Polynomial R →ₐ[R] A).commutes r)

theorem tailX_base : tailX K R ρ ≫ Spec.map (CommRingCat.ofHom
    (algebraMap R (Polynomial R))) = W true ≫ p := by
  rw [BaseChange.polynomialChart_ground, tailX, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun r =>
    (Polynomial.aeval (C a * X) : Polynomial R →ₐ[R] Polynomial R).commutes r)

theorem affineX_near : centralMorphism K R ρ true ≫ affineX K R ρ =
    ActualOverlaps.laurentToPolynomial R ≫ tailX K R ρ := by
  rw [← centralRingMap_Spec, affineX, ActualOverlaps.laurentToPolynomial, tailX,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change centralRingMap K R ρ true (nodeX K R ρ (C r)) =
      Polynomial.toLaurent (Polynomial.aeval (C a * X) (C r))
    simp only [nodeX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
      centralRingMap_ground]
    exact (Polynomial.toLaurent_C r).symm
  change centralRingMap K R ρ true (nodeX K R ρ X) =
    Polynomial.toLaurent (Polynomial.aeval (C a * X) X)
  simp only [nodeX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
    centralRingMap_x, ite_true, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]

theorem affineX_far : centralMorphism K R ρ false ≫ affineX K R ρ =
    RelativeP1.overlapMorphism R false := by
  rw [← centralRingMap_Spec, affineX, RelativeP1.overlapMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change centralRingMap K R ρ false (nodeX K R ρ (C r)) = overlapRingMap R false (C r)
    simp only [nodeX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_C,
      centralRingMap_ground, overlapRingMap_C]
  change centralRingMap K R ρ false (nodeX K R ρ X) = overlapRingMap R false X
  simp only [nodeX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X,
    centralRingMap_x, overlapRingMap_X]
  rfl

private def flipLaurent : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
    Spec (CommRingCat.of (LaurentPolynomial R)) :=
  Spec.map (CommRingCat.ofHom LaurentPolynomial.invert.toRingHom)

@[reassoc]
private theorem flip_overlap (b : Bool) : flipLaurent R ≫ overlapMorphism R b =
    overlapMorphism R (!b) := by
  rw [flipLaurent, overlapMorphism, overlapMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change LaurentPolynomial.invert (overlapRingMap R b (C r)) = overlapRingMap R (!b) (C r)
    rw [overlapRingMap_C, overlapRingMap_C, LaurentPolynomial.invert_C]
  change LaurentPolynomial.invert (overlapRingMap R b X) = overlapRingMap R (!b) X
  cases b <;> simp [overlapRingMap_X]

theorem overlap (b : Bool) : ActualOverlaps.laurentToPolynomial R ≫ H (!b) =
    centralMorphism K R ρ false ≫ affineX K R ρ ≫ H b := by
  have hw : ActualOverlaps.laurentToPolynomial R = RelativeP1.overlapMorphism R true := by
    rw [ActualOverlaps.laurentToPolynomial, RelativeP1.overlapMorphism, positive_overlap]
  rw [hw, ← Category.assoc, affineX_far]
  cases b
  · exact (overlap_square K R ρ).symm
  have he := congrArg (flipLaurent R ≫ ·) (overlap_square K R ρ)
  simp only [flip_overlap_assoc] at he
  exact he

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
