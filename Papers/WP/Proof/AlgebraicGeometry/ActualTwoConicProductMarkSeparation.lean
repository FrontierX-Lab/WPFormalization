import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductSmoothMarks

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
variable (τ : Polynomial K →+* R)
    (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ)


local notation "u" => left K R ρ τ h
local notation "v" => right K R ρ τ h
local notation "proj" => projection K R ρ τ h
local notation "N" => near K R ρ
local notation "F" => far K R ρ τ h
local notation "W'" => BaseChange.polynomialChart K R τ false

open WP.Geometry.Prestable
local notation "b" => BaseChange.scalarValue K R τ
local notation "T" => Spec (CommRingCat.of R)
local notation "E" => Spec (CommRingCat.of (Polynomial R))

private theorem mem_at (r : R) (x : T) : X - C r ∈ (value R r x).asIdeal := by
  change Polynomial.eval r (X - C r) ∈ x.asIdeal
  simp

theorem value_apart {r s : R} (d : IsUnit (r - s)) (x y : T) : value R r x ≠ value R s y := by
  intro e
  have he := mem_at R s y
  rw [← e] at he
  change Polynomial.eval r (X - C s) ∈ x.asIdeal at he
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
  exact x.asIdeal.notMem_of_isUnit d he

private theorem value_quotient (r : R) (x : T) (i : Bool)
    (z : Spec (CommRingCat.of (LaurentPolynomial R))) (hz : overlapMorphism R i z = value R r x) :
    Ideal.Quotient.mk z.asIdeal (LaurentPolynomial.C r) =
      Ideal.Quotient.mk z.asIdeal (overlapRingMap R i X) := by
  have hw := mem_at R r x
  rw [← hz] at hw
  change overlapRingMap R i (X - C r) ∈ z.asIdeal at hw
  rw [map_sub, overlapRingMap_C] at hw
  exact (Ideal.Quotient.eq.mpr hw).symm

/-- In opposite affine charts, two values are disjoint if one minus their product
is invertible. This holds scheme-theoretically on arbitrary base rings. -/
theorem reciprocal_apart {r s : R} (d : IsUnit (r * s - 1)) (x y : T) :
    H false (value R r x) ≠ H true (value R s y) := by
  intro e
  obtain ⟨z, hz, hw⟩ := Scheme.exists_preimage_of_isPullback
    (overlap_isPullback K R ρ) _ _ e.symm
  have hu := value_quotient R r x false z hw
  have hv := value_quotient R s y true z hz
  have hk : LaurentPolynomial.C (r * s - 1) ∈ z.asIdeal := by
    rw [map_sub, map_mul, map_one, ← Ideal.Quotient.eq, map_mul, hu, hv, ← map_mul]
    rw [overlapRingMap_X, overlapRingMap_X]
    change Ideal.Quotient.mk z.asIdeal
      (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) = _
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  exact z.asIdeal.notMem_of_isUnit (d.map LaurentPolynomial.C) hk

theorem apart_tails {r s : R} (d : IsUnit ((a * r) * (b * s) - 1)) :
    Disjoint (Set.range (onLeft K R ρ τ h r)) (Set.range (onRight K R ρ τ h s)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hw : onLeft K R ρ τ h r ≫ v ≫ F = value R (a * r) ≫ H false := by
    rw [onLeft_right_assoc, far_affine]
  have hz : onRight K R ρ τ h s ≫ v ≫ F = value R (b * s) ≫ H true := by
    rw [← show u ≫ N = v ≫ F from pullback.condition, onRight_left_assoc, near_affine]
  apply reciprocal_apart K R ρ d x y
  change (value R (a * r) ≫ H false) x = (value R (b * s) ≫ H true) y
  rw [← hw, ← hz]
  exact congrArg (v ≫ F) hy.symm

theorem apart_left (d : IsUnit (a - 1)) (r : R) (hr : r = 0 ∨ r = 1) :
    Disjoint (Set.range (onLeft K R ρ τ h r)) (Set.range (onCentre K R ρ τ h)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hd : IsUnit (a * r - 1) := by rcases hr with rfl | rfl <;> simp [d]
  apply value_apart R hd x y
  apply (W').isOpenEmbedding.injective
  change (value R (a * r) ≫ W') x = (value R 1 ≫ W') y
  rw [← onLeft_right K R ρ τ h, ← onCentre_right K R ρ τ h, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply, hy]

theorem apart_right (d : IsUnit (b - 1)) (r : R) (hr : r = 0 ∨ r = 1) :
    Disjoint (Set.range (onRight K R ρ τ h r)) (Set.range (onCentre K R ρ τ h)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hd : IsUnit (b * r - 1) := by rcases hr with rfl | rfl <;> simp [d]
  apply value_apart R hd x y
  apply (W false).isOpenEmbedding.injective
  change (value R (b * r) ≫ W false) x = (value R 1 ≫ W false) y
  rw [← onRight_left K R ρ τ h, ← onCentre_left K R ρ τ h, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply, hy]

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
