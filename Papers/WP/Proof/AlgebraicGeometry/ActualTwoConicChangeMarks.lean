import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicChangePullback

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

variable (δ : Polynomial K →+* S) (d : φ.comp τ = δ)
    (h₁ : RelativeP1.coefficientMap K S δ = RelativeP1.coefficientMap K S σ)

local notation "λ₁" => conicChange K R τ S φ δ d
local notation "u₁" => left K S σ δ h₁
local notation "v₁" => right K S σ δ h₁
local notation "proj₁" => projection K S σ δ h₁
local notation "N₁" => near K S σ
local notation "F₁" => far K S σ δ h₁
local notation "Π₁" => total K S σ δ h₁
local notation "Π₀" => total K R ρ τ h

local notation "γ" => totalChange K R ρ τ h S φ σ e δ d h₁

theorem change_value (i : Bool) (r : R) :
    value S (φ r) ≫ W₁ i ≫ κ = s ≫ value R r ≫ W i := by
  rw [polynomial_change, ← Category.assoc, value_change, Category.assoc]

theorem change_left (r : R) :
    onLeft K S σ δ h₁ (φ r) ≫ γ = s ≫ onLeft K R ρ τ h r := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ u = (_ ≫ _) ≫ u
    rw [Category.assoc, totalChange_left, onLeft_left_assoc, Category.assoc,
      onLeft_left, change_value]
  change (_ ≫ _) ≫ v = (_ ≫ _) ≫ v
  rw [Category.assoc, totalChange_right, onLeft_right_assoc, Category.assoc, onLeft_right,
      ← scalar_change K R ρ S φ σ e, ← map_mul, change_value]

theorem change_right (r : R) :
    onRight K S σ δ h₁ (φ r) ≫ γ = s ≫ onRight K R ρ τ h r := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ u = (_ ≫ _) ≫ u
    rw [Category.assoc, totalChange_left, onRight_left_assoc, Category.assoc, onRight_left,
      ← scalar_change K R τ S φ δ d, ← map_mul, change_value]
  change (_ ≫ _) ≫ v = (_ ≫ _) ≫ v
  rw [Category.assoc, totalChange_right, onRight_right_assoc, Category.assoc,
    onRight_right, change_value]

theorem change_centre : onCentre K S σ δ h₁ ≫ γ = s ≫ onCentre K R ρ τ h := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ u = (_ ≫ _) ≫ u
    rw [Category.assoc, totalChange_left, onCentre_left_assoc, Category.assoc,
      onCentre_left]
    simpa only [map_one] using change_value K R ρ S φ σ e false 1
  change (_ ≫ _) ≫ v = (_ ≫ _) ≫ v
  rw [Category.assoc, totalChange_right, onCentre_right_assoc, Category.assoc,
    onCentre_right]
  simpa only [map_one] using change_value K R τ S φ δ d false 1

theorem change_marks (i : Fin 5) : marks K S σ δ h₁ i ≫ γ = s ≫ marks K R ρ τ h i := by
  fin_cases i
  · simpa only [map_zero] using! change_left K R ρ τ h S φ σ e δ d h₁ 0
  · simpa only [map_one] using! change_left K R ρ τ h S φ σ e δ d h₁ 1
  · exact change_centre K R ρ τ h S φ σ e δ d h₁
  · simpa only [map_zero] using! change_right K R ρ τ h S φ σ e δ d h₁ 0
  simpa only [map_one] using! change_right K R ρ τ h S φ σ e δ d h₁ 1

/-- Pulling the actual stable family along a ring map gives the model formed
directly from the two specialized parameters, preserving all five labels. -/
def change_isomorphism
    (ha : IsUnit (a - 1)) (hb : IsUnit (b - 1)) (hab : IsUnit (a * b - 1))
    (ha' : IsUnit (BaseChange.scalarValue K S σ - 1))
    (hb' : IsUnit (BaseChange.scalarValue K S δ - 1))
    (hab' : IsUnit (BaseChange.scalarValue K S σ * BaseChange.scalarValue K S δ - 1)) :
    stable K S σ δ h₁ ha' hb' hab' ⟶
      cartesianStableFamily (stable K R ρ τ h ha hb hab) (s) :=
  FreshMark.toMarkedIso (totalChange_square K R ρ τ h S φ σ e δ d h₁)
    (change_marks K R ρ τ h S φ σ e δ d h₁)

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
