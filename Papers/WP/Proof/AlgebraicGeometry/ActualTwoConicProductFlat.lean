import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProduct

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

/-- The open where the left contraction is unchanged. -/
abbrev overLeft := pullback.fst (u) (W false)

/-- The open where the right contraction is unchanged. -/
abbrev overRight := pullback.fst (v) (W')

theorem overLeft_open : IsOpenImmersion (overLeft K R ρ τ h ≫ v) := by
  have hc := (IsPullback.of_hasPullback (u) (W false)).paste_horiz
    (IsPullback.of_hasPullback (N) (F)).flip
  rw [near_affine] at hc
  exact MorphismProperty.of_isPullback hc.flip inferInstance

theorem overRight_open : IsOpenImmersion (overRight K R ρ τ h ≫ u) := by
  have hc := (IsPullback.of_hasPullback (v) (W')).paste_horiz
    (IsPullback.of_hasPullback (N) (F))
  rw [far_affine] at hc
  exact MorphismProperty.of_isPullback hc.flip inferInstance

theorem covers (x : total K R ρ τ h) :
    x ∈ Set.range (overLeft K R ρ τ h) ∨ x ∈ Set.range (overRight K R ρ τ h) := by
  obtain ⟨i, z, hz⟩ := (RelativeP1.twoChartCover K R ρ).exists_eq ((u ≫ N) x)
  change Bool at i
  change (H i) z = (u ≫ N) x at hz
  cases i
  · right
    change x ∈ (pullback.fst (v) (W')).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst (W') (v), ← far_preimage K R ρ τ h,
      ← Scheme.Hom.comp_preimage]
    rw [show u ≫ N = v ≫ F from pullback.condition] at hz
    exact ⟨z, hz⟩
  left
  change x ∈ (pullback.fst (u) (W false)).opensRange
  rw [Scheme.Hom.opensRange_pullbackFst (W false) (u), ← preimage K R ρ false,
    ← Scheme.Hom.comp_preimage]
  exact ⟨z, hz⟩

def domain : Bool → Scheme.{0}
  | false => pullback (u) (W false)
  | true => pullback (v) (W')

def inclusion : (i : Bool) → domain K R ρ τ h i ⟶ total K R ρ τ h
  | false => overLeft K R ρ τ h
  | true => overRight K R ρ τ h

def opens : (total K R ρ τ h).OpenCover :=
  .mkOfCovers Bool (domain K R ρ τ h) (inclusion K R ρ τ h)
    (fun x => by
      rcases covers K R ρ τ h x with hx | hx
      · exact ⟨false, hx⟩
      exact ⟨true, hx⟩)
    (fun i => by
      cases i
      · exact inferInstanceAs (IsOpenImmersion (overLeft K R ρ τ h))
      exact inferInstanceAs (IsOpenImmersion (overRight K R ρ τ h)))

theorem projection_flat : Flat (proj) := by
  have ht := ProjectiveSmoothing.structureMorphism_flat K
  have : Flat (p) := MorphismProperty.pullback_snd _ _ ht
  have : Flat (BaseChange.structureMorphism K R τ) := MorphismProperty.pullback_snd _ _ ht
  apply IsZariskiLocalAtSource.of_openCover (P := @Flat) (opens K R ρ τ h)
  intro i
  change Bool at i
  cases i
  · change Flat (overLeft K R ρ τ h ≫ proj)
    rw [projection_right, ← Category.assoc]
    have := overLeft_open K R ρ τ h
    infer_instance
  change Flat (overRight K R ρ τ h ≫ u ≫ p)
  rw [← Category.assoc]
  have := overRight_open K R ρ τ h
  infer_instance

theorem projection_finite_presentation : LocallyOfFinitePresentation (proj) := by
  have := ProjectiveSmoothing.structureMorphism_proper K
  have : LocallyOfFinitePresentation (p) := MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFinitePresentation (BaseChange.structureMorphism K R τ) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) (opens K R ρ τ h)
  intro i
  change Bool at i
  cases i
  · change LocallyOfFinitePresentation (overLeft K R ρ τ h ≫ proj)
    rw [projection_right, ← Category.assoc]
    have := overLeft_open K R ρ τ h
    infer_instance
  change LocallyOfFinitePresentation (overRight K R ρ τ h ≫ u ≫ p)
  rw [← Category.assoc]
  have := overRight_open K R ρ τ h
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
