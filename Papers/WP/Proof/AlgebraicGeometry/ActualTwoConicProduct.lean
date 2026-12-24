import Papers.WP.Proof.AlgebraicGeometry.ActualConicContractionProper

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

/-- The two smoothing parameters are arbitrary and share only the coefficient action. -/
def align : RelativeP1.Line K R τ ≅ L :=
  pullback.congrHom rfl (show basePoint K R τ = basePoint K R ρ by rw [basePoint, basePoint, h])

@[reassoc]
theorem align_base : (align K R ρ τ h).hom ≫ RelativeP1.toBase K R ρ =
    RelativeP1.toBase K R τ := by
  simp [align, RelativeP1.toBase]

@[reassoc]
theorem align_line : (align K R ρ τ h).hom ≫ RelativeP1.toLine K R ρ =
    RelativeP1.toLine K R τ := by
  simp [align, RelativeP1.toLine]

@[reassoc]
theorem align_chart (b : Bool) :
    RelativeP1.polynomialChart K R τ b ≫ (align K R ρ τ h).hom = H b := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ RelativeP1.toLine K R ρ = _ ≫ RelativeP1.toLine K R ρ
    rw [Category.assoc, align_line, polynomialChart_original, polynomialChart_original, h]
  · change (_ ≫ _) ≫ RelativeP1.toBase K R ρ = _ ≫ RelativeP1.toBase K R ρ
    rw [Category.assoc, align_base, RelativeP1.polynomialChart_ground,
      RelativeP1.polynomialChart_ground]

abbrev near := morphism K R ρ false

abbrev far := morphism K R τ true ≫ (align K R ρ τ h).hom

@[reassoc]
theorem far_base : far K R ρ τ h ≫ RelativeP1.toBase K R ρ =
    BaseChange.structureMorphism K R τ := by
  rw [far, Category.assoc, align_base, over_base]

@[reassoc]
theorem near_affine : W false ≫ near K R ρ = H true := polynomial_morphism K R ρ false false

@[reassoc]
theorem far_affine : BaseChange.polynomialChart K R τ false ≫ far K R ρ τ h = H false := by
  rw [far, polynomial_morphism_assoc]
  exact align_chart K R ρ τ h false

theorem far_preimage : far K R ρ τ h ⁻¹ᵁ (H false).opensRange =
    (BaseChange.polynomialChart K R τ false).opensRange := by
  rw [far, Scheme.Hom.comp_preimage]
  have hw : (align K R ρ τ h).hom ⁻¹ᵁ (H false).opensRange =
      (RelativeP1.polynomialChart K R τ false).opensRange := by
    apply SetLike.ext'
    ext x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, (align K R ρ τ h).hom.homeomorph.injective ?_⟩
      change (RelativeP1.polynomialChart K R τ false ≫ (align K R ρ τ h).hom) y = _
      rw [align_chart]
      exact hy
    · rintro ⟨y, rfl⟩
      exact ⟨y, congrArg (fun f => f y) (align_chart K R ρ τ h false).symm⟩
  rw [hw]
  exact preimage K R τ true

/-- The two opposite contractions realize a simultaneous smoothing. -/
abbrev total := pullback (near K R ρ) (far K R ρ τ h)

abbrev left : total K R ρ τ h ⟶ Y := pullback.fst _ _

abbrev right : total K R ρ τ h ⟶ BaseChange.Fibre K R τ := pullback.snd _ _

def projection : total K R ρ τ h ⟶ Spec (CommRingCat.of R) := left K R ρ τ h ≫ p

theorem projection_right : projection K R ρ τ h =
    right K R ρ τ h ≫ BaseChange.structureMorphism K R τ := by
  rw [projection, ← over_base K R ρ false, ← far_base K R ρ τ h, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ RelativeP1.toBase K R ρ)
    (pullback.condition (f := near K R ρ) (g := far K R ρ τ h))

theorem projection_proper : IsProper (projection K R ρ τ h) := by
  have : IsProper (p) := MorphismProperty.pullback_snd _ _
    (ProjectiveSmoothing.structureMorphism_proper K)
  have := proper K R τ true
  have : IsProper (far K R ρ τ h) := by unfold far; infer_instance
  unfold projection left
  infer_instance


end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
