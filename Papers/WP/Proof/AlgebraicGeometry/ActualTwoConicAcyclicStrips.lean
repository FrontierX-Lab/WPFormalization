import Papers.WP.Proof.AlgebraicGeometry.ActualConicStripAcyclic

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

theorem strip_preimage (s : Bool) (x : Y) :
    morphism K R ρ s x ∈ Set.range (H s) ↔ x ∈ Set.range (q) ∨ x ∈ Set.range (W true) := by
  constructor
  · intro hx
    obtain ⟨i, z, rfl⟩ := (BaseChange.chartCover K R ρ).exists_eq x
    change Fin 3 at i
    fin_cases i
    · left
      change (W false ≫ morphism K R ρ s) z ∈ Set.range (H s) at hx
      rw [polynomial_morphism] at hx
      change H (!s) z ∈ Set.range (H s) at hx
      change z ∈ W false ⁻¹ᵁ (q).opensRange
      rw [BaseChange.quotientChart_range, ActualOverlaps.polynomialChart_preimage_z]
      obtain ⟨t, ht⟩ := hx
      cases s
      · rw [← RelativeP1.overlapMorphism_range R true]
        obtain ⟨u, hu, _⟩ := Scheme.exists_preimage_of_isPullback
          (overlap_isPullback K R ρ) z t ht.symm
        exact ⟨u, hu⟩
      rw [← RelativeP1.overlapMorphism_range R false]
      obtain ⟨u, _, hu⟩ := Scheme.exists_preimage_of_isPullback
        (overlap_isPullback K R ρ) t z ht
      exact ⟨u, hu⟩
    · exact .inr ⟨z, rfl⟩
    exact .inl ⟨z, rfl⟩
  rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · change (q ≫ morphism K R ρ s) t ∈ _
    rw [central_morphism]
    exact ⟨affineX K R ρ t, rfl⟩
  change (W true ≫ morphism K R ρ s) t ∈ _
  rw [polynomial_morphism]
  exact ⟨tailX K R ρ t, rfl⟩

theorem range_iff {D U V X : Scheme.{0}} {i : D ⟶ U} {j : D ⟶ V} {f : U ⟶ X} {g : V ⟶ X}
    (e : IsPullback i j f g) (x : U) : x ∈ Set.range i ↔ f x ∈ Set.range g := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨j z, congrArg (fun k => k z) e.w.symm⟩
  rintro ⟨z, hz⟩
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback e x z hz.symm
  exact ⟨y, hy⟩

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

theorem overRight_acyclic : FibreAcyclic (overRight K R ρ τ h ≫ proj) := by
  have hc := (IsPullback.of_hasPullback (v) (W')).paste_horiz (IsPullback.of_hasPullback (N) (F))
  rw [far_affine] at hc
  rw [projection, ← Category.assoc]
  have := overRight_open K R ρ τ h
  exact strip_acyclic K R ρ _ fun x => (range_iff hc x).trans (strip_preimage K R ρ false x)

theorem overLeft_acyclic : FibreAcyclic (overLeft K R ρ τ h ≫ proj) := by
  have hc := (IsPullback.of_hasPullback (u) (W false)).paste_horiz
    (IsPullback.of_hasPullback (N) (F)).flip
  rw [near_affine] at hc
  rw [projection_right, ← Category.assoc]
  have := overLeft_open K R ρ τ h
  apply strip_acyclic K R τ
  intro x
  rw [range_iff hc, ← strip_preimage K R τ true x]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, (align K R ρ τ h).hom.homeomorph.injective ?_⟩
    change (RelativeP1.polynomialChart K R τ true ≫ (align K R ρ τ h).hom) z = _
    rw [align_chart]
    exact hz
  rintro ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [← align_chart K R ρ τ h true]
  exact congrArg (align K R ρ τ h).hom hz

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
