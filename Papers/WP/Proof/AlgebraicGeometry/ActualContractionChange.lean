import Papers.WP.Proof.AlgebraicGeometry.ActualNodeContractionBaseChange

/-! Compatibility of the actual five-point conic model with affine base change. -/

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

variable (S : Type) [CommRing S] (φ : R →+* S)
    (σ : Polynomial K →+* S) (e : φ.comp ρ = σ)
local notation "Y₁" => BaseChange.Fibre K S σ
local notation "p₁" => BaseChange.structureMorphism K S σ
local notation "q₁" => BaseChange.quotientChart K S σ
local notation "W₁" => BaseChange.polynomialChart K S σ
local notation "H₁" => RelativeP1.polynomialChart K S σ
local notation "L₁" => RelativeP1.Line K S σ
local notation "s" => Spec.map (CommRingCat.ofHom φ)

local notation "κ" => conicChange K R ρ S φ σ e

include e in
theorem absolute_change (b : Bool) :
    affineChange R S φ ≫ H b ≫ RelativeP1.toLine K R ρ =
      H₁ b ≫ RelativeP1.toLine K S σ := by
  rw [polynomialChart_original, polynomialChart_original, affineChange, ← Category.assoc,
    ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change (t.map (RelativeP1.coefficientMap K R ρ)).map φ =
    t.map (RelativeP1.coefficientMap K S σ)
  rw [Polynomial.map_map, coefficient_change K R ρ S φ σ e]

include e in
@[reassoc]
theorem tail_change : affineChange R S φ ≫ tailX K R ρ =
    tailX K S σ ≫ affineChange R S φ := by
  rw [affineChange, tailX, tailX, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change (Polynomial.aeval (C a * X) (C r)).map φ =
      Polynomial.aeval (C (BaseChange.scalarValue K S σ) * X) ((C r).map φ)
    simp
  change (Polynomial.aeval (C a * X) X).map φ =
    Polynomial.aeval (C (BaseChange.scalarValue K S σ) * X) ((X : Polynomial R).map φ)
  simp only [Polynomial.aeval_X, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C,
    scalar_change K R ρ S φ σ e]

/-- Compatibility with the absolute projective-line coordinate. -/
theorem contraction_change (b : Bool) :
    κ ≫ morphism K R ρ b ≫ RelativeP1.toLine K R ρ =
      morphism K S σ b ≫ RelativeP1.toLine K S σ := by
  apply Scheme.Cover.hom_ext (BaseChange.chartCover K S σ)
  intro i
  change Fin 3 at i
  change BaseChange.chartMap K S σ i ≫ _ = BaseChange.chartMap K S σ i ≫ _
  fin_cases i
  · change W₁ false ≫ _ = W₁ false ≫ _
    rw [polynomial_change_assoc, ← Category.assoc (W false), polynomial_morphism,
      ← Category.assoc (W₁ false), polynomial_morphism]
    exact absolute_change K R ρ S φ σ e (!b)
  · change W₁ true ≫ _ = W₁ true ≫ _
    rw [polynomial_change_assoc, ← Category.assoc (W true), polynomial_morphism,
      ← Category.assoc (W₁ true), polynomial_morphism, infinity, infinity, Category.assoc,
      Category.assoc, tail_change_assoc K R ρ S φ σ e, absolute_change K R ρ S φ σ e]
  exact centre_change K R ρ S φ σ e b

theorem value_change (r : R) : value S (φ r) ≫ affineChange R S φ = s ≫ value R r := by
  rw [value, value, affineChange, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro t
    change Polynomial.eval (φ r) ((C t).map φ) = φ (Polynomial.eval r (C t))
    simp
  change Polynomial.eval (φ r) ((X : Polynomial R).map φ) = φ (Polynomial.eval r X)
  simp

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
