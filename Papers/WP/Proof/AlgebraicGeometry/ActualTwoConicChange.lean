import Papers.WP.Proof.AlgebraicGeometry.ActualContractionChange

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

private theorem eq_by_first {D U V B Z G J : Scheme.{0}}
    (t : Z ⟶ G) (r : Z ⟶ B) (l : G ⟶ J) (a₀ : B ⟶ J)
    (ht : IsPullback t r l a₀)
    (i : U ⟶ Z) (j : V ⟶ Z) (f : U ⟶ B) (g : V ⟶ B) (i' : U ⟶ G) (j' : V ⟶ G)
    (hi : i ≫ r = f) (hj : j ≫ r = g) (hi' : i ≫ t = i') (hj' : j ≫ t = j')
    (x : D ⟶ U) (z : D ⟶ V) (hc : x ≫ f = z ≫ g) :
    x ≫ i = z ≫ j ↔ x ≫ i' = z ≫ j' := by
  rw [← hi', ← hj', ← Category.assoc, ← Category.assoc]
  refine ⟨fun e => congrArg (· ≫ t) e, fun e => ht.hom_ext e ?_⟩
  rw [Category.assoc, Category.assoc, hi, hj, hc]

theorem absolute_equal {D : Scheme.{0}} (x : D ⟶ Y) (z : D ⟶ BaseChange.Fibre K R τ)
    (hc : x ≫ p = z ≫ BaseChange.structureMorphism K R τ) :
    x ≫ N = z ≫ F ↔
      x ≫ morphism K R ρ false ≫ RelativeP1.toLine K R ρ =
        z ≫ morphism K R τ true ≫ RelativeP1.toLine K R τ := by
  have hf : F ≫ RelativeP1.toLine K R ρ =
      morphism K R τ true ≫ RelativeP1.toLine K R τ := by
    rw [far, Category.assoc, align_line]
  exact eq_by_first (RelativeP1.toLine K R ρ) (RelativeP1.toBase K R ρ)
    (NonzeroProjectiveLine.lineStructureMorphism K) (RelativeP1.basePoint K R ρ)
    (IsPullback.of_hasPullback _ _) (N) (F) (p) (BaseChange.structureMorphism K R τ)
    (morphism K R ρ false ≫ RelativeP1.toLine K R ρ)
    (morphism K R τ true ≫ RelativeP1.toLine K R τ)
    (over_base K R ρ false) (far_base K R ρ τ h) rfl hf x z hc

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

theorem match_change {D : Scheme.{0}} (x : D ⟶ Y₁) (z : D ⟶ BaseChange.Fibre K S δ)
    (hc : x ≫ p₁ = z ≫ BaseChange.structureMorphism K S δ) :
    x ≫ N₁ = z ≫ F₁ ↔ (x ≫ κ) ≫ N = (z ≫ λ₁) ≫ F := by
  have hm : (x ≫ κ) ≫ p = (z ≫ λ₁) ≫ BaseChange.structureMorphism K R τ := by
    rw [Category.assoc, Category.assoc, conicChange_base, conicChange_base,
      ← Category.assoc, ← Category.assoc, hc]
  rw [absolute_equal K R ρ τ h _ _ hm, absolute_equal K S σ δ h₁ _ _ hc,
    Category.assoc, Category.assoc z, contraction_change, contraction_change]

def totalChange : Π₁ ⟶ Π₀ :=
  pullback.lift (u₁ ≫ κ) (v₁ ≫ λ₁) ((match_change K R ρ τ h S φ σ e δ d h₁ (u₁) (v₁)
    (projection_right K S σ δ h₁)).mp (pullback.condition (f := N₁) (g := F₁)))

local notation "γ" => totalChange K R ρ τ h S φ σ e δ d h₁

@[reassoc]
theorem totalChange_left : γ ≫ u = u₁ ≫ κ := pullback.lift_fst _ _ _

@[reassoc]
theorem totalChange_right : γ ≫ v = v₁ ≫ λ₁ := pullback.lift_snd _ _ _

theorem totalChange_base : γ ≫ proj = proj₁ ≫ s := by
  rw [projection, projection, ← Category.assoc, totalChange_left, Category.assoc,
    conicChange_base, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
