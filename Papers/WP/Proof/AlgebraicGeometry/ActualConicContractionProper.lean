import Papers.WP.Proof.AlgebraicGeometry.ActualConicContractionMap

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

variable (b : Bool)

@[reassoc]
theorem over_base : morphism K R ρ b ≫ RelativeP1.toBase K R ρ = p := by
  apply Scheme.Cover.hom_ext (BaseChange.chartCover K R ρ)
  intro i
  change Fin 3 at i
  change BaseChange.chartMap K R ρ i ≫ _ ≫ _ = BaseChange.chartMap K R ρ i ≫ p
  rw [chart_morphism_assoc]
  fin_cases i
  · exact (RelativeP1.polynomialChart_ground K R ρ (!b)).trans
      (BaseChange.polynomialChart_ground K R ρ false).symm
  · change (tailX K R ρ ≫ H b) ≫ RelativeP1.toBase K R ρ = W true ≫ p
    rw [Category.assoc, RelativeP1.polynomialChart_ground, tailX_base]
  · change (affineX K R ρ ≫ H b) ≫ RelativeP1.toBase K R ρ = q ≫ p
    rw [Category.assoc, RelativeP1.polynomialChart_ground, affineX_base]

theorem proper : IsProper (morphism K R ρ b) := by
  have h₁ := ProjectiveSmoothing.structureMorphism_proper K
  have h₂ := ProjectiveLineRigidity.lineStructure_proper K
  have : IsProper (morphism K R ρ b ≫ RelativeP1.toBase K R ρ) := by
    rw [over_base]
    exact MorphismProperty.pullback_snd _ _ h₁
  have : IsProper (RelativeP1.toBase K R ρ) := MorphismProperty.pullback_snd _ _ h₂
  exact IsProper.of_comp _ (RelativeP1.toBase K R ρ)

private theorem reciprocal_range :
    H b ⁻¹ᵁ (H (!b)).opensRange = PrimeSpectrum.basicOpen (X : Polynomial R) := by
  cases b
  · exact primary_preimage_infinity K R ρ
  change H true ⁻¹ᵁ (H false).opensRange = _
  rw [← RelativeP1.overlapMorphism_range R true]
  apply SetLike.ext'
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (overlap_isPullback K R ρ)
      x y hy.symm
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨overlapMorphism R false z, congrArg (fun f => f z) (overlap_square K R ρ)⟩

private theorem centre_range :
    (q) ⁻¹ᵁ (morphism K R ρ b ⁻¹ᵁ (H (!b)).opensRange) =
      (q) ⁻¹ᵁ (W false).opensRange := by
  rw [← Scheme.Hom.comp_preimage, central_morphism, centre, Scheme.Hom.comp_preimage,
    reciprocal_range, BaseChange.polynomialChart_range]
  change affineX K R ρ ⁻¹ᵁ PrimeSpectrum.basicOpen (X : Polynomial R) =
    (q) ⁻¹ᵁ BaseChange.chartOpen K R ρ 0
  rw [BaseChange.quotientChart_preimage_standard, affineX]
  erw [SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (nodeX K R ρ X) = _
  rw [nodeX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X]
  rfl

private theorem tail_range :
    W true ⁻¹ᵁ (morphism K R ρ b ⁻¹ᵁ (H (!b)).opensRange) =
      W true ⁻¹ᵁ (W false).opensRange := by
  rw [← Scheme.Hom.comp_preimage, polynomial_morphism, infinity, Scheme.Hom.comp_preimage,
    reciprocal_range, BaseChange.polynomialChart_range]
  change tailX K R ρ ⁻¹ᵁ PrimeSpectrum.basicOpen (X : Polynomial R) =
    W true ⁻¹ᵁ BaseChange.chartOpen K R ρ 0
  rw [BaseChange.polynomialChart_preimage_standard, tailX]
  erw [SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (Polynomial.aeval (C a * X) X) =
    PrimeSpectrum.basicOpen (C a * X ^ 2)
  rw [Polynomial.aeval_X, PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_mul,
    PrimeSpectrum.basicOpen_pow _ 2 (by decide)]

theorem preimage : morphism K R ρ b ⁻¹ᵁ (H (!b)).opensRange = (W false).opensRange := by
  apply SetLike.ext'
  ext x
  constructor
  · intro hx
    obtain ⟨i, z, rfl⟩ := (BaseChange.chartCover K R ρ).exists_eq x
    change Fin 3 at i
    fin_cases i
    · exact ⟨z, rfl⟩
    · exact (SetLike.ext_iff.mp (tail_range K R ρ b) z).mp hx
    · exact (SetLike.ext_iff.mp (centre_range K R ρ b) z).mp hx
  · rintro ⟨t, rfl⟩
    change (W false ≫ morphism K R ρ b) t ∈ (H (!b)).opensRange
    rw [polynomial_morphism]
    exact ⟨t, rfl⟩

/-- The contraction is an isomorphism over the whole opposite affine chart,
including every section supported over the nonunit locus of the parameter. -/
theorem square : IsPullback (𝟙 _) (W false) (H (!b)) (morphism K R ρ b) := by
  apply IsOpenImmersion.isPullback
  · rw [polynomial_morphism, Category.id_comp]
    rfl
  exact preimage K R ρ b

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
