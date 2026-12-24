import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedParameterPair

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

def affineChange : Spec (CommRingCat.of (Polynomial S)) ⟶
    Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))

include e in
theorem coefficient_change : φ.comp (RelativeP1.coefficientMap K R ρ) =
    RelativeP1.coefficientMap K S σ := by subst σ; rfl

include e in
theorem scalar_change : φ (BaseChange.scalarValue K R ρ) = BaseChange.scalarValue K S σ :=
  RingHom.congr_fun e X

include e in
theorem field_change : s ≫ BaseChange.fieldPoint K R ρ = BaseChange.fieldPoint K S σ := by
  rw [BaseChange.fieldPoint, BaseChange.fieldPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e]

def conicChange (e : φ.comp ρ = σ) : Y₁ ⟶ Y :=
  pullback.lift (BaseChange.toTotal K S σ) (p₁ ≫ s) (by
    rw [BaseChange.base_square, Category.assoc, field_change K R ρ S φ σ e])

local notation "κ" => conicChange K R ρ S φ σ e

@[reassoc]
theorem conicChange_base : κ ≫ p = p₁ ≫ s := pullback.lift_snd _ _ _

@[reassoc]
theorem conicChange_total : κ ≫ BaseChange.toTotal K R ρ = BaseChange.toTotal K S σ :=
  pullback.lift_fst _ _ _

theorem conicChange_square : IsPullback (κ) (p₁) (p) (s) := by
  apply IsPullback.of_right _ (conicChange_base K R ρ S φ σ e)
    (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K)
      (BaseChange.fieldPoint K R ρ))
  change IsPullback (κ ≫ BaseChange.toTotal K R ρ) (p₁)
    (ProjectiveSmoothing.structureMorphism K) (s ≫ BaseChange.fieldPoint K R ρ)
  rw [conicChange_total, field_change K R ρ S φ σ e]
  exact IsPullback.of_hasPullback _ _

@[reassoc]
theorem polynomial_change (b : Bool) :
    W₁ b ≫ κ = affineChange R S φ ≫ W b := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ BaseChange.toTotal K R ρ = (_ ≫ _) ≫ BaseChange.toTotal K R ρ
    rw [Category.assoc, conicChange_total, BaseChange.polynomialChart_total, Category.assoc,
      BaseChange.polynomialChart_total, affineChange, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change t.map σ = (t.map ρ).map φ
    rw [Polynomial.map_map, e]
  change (_ ≫ _) ≫ p = (_ ≫ _) ≫ p
  rw [Category.assoc, conicChange_base, BaseChange.polynomialChart_ground_assoc,
    Category.assoc, BaseChange.polynomialChart_ground, affineChange,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change C (φ r) = (C r).map φ
  rw [Polynomial.map_C]

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
