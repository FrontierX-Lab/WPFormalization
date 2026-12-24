import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicOpenConnected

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

abbrev GeoPreconnected {D S : Scheme.{0}} (r : D ⟶ S) :=
  geometrically (fun x => PreconnectedSpace ↥x) r

theorem geo_preconnected {D S U V : Scheme.{0}} (r : D ⟶ S)
    [GeometricallyConnected r] (i : U ⟶ D) (j : V ⟶ D) [IsOpenImmersion i]
    [IsOpenImmersion j] [GeometricallyIrreducible (j ≫ r)]
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) : GeoPreconnected (i ≫ r) := by
  intro M _ y Z f g e
  let t := pullback.fst r y
  let l := pullback.lift (f ≫ i) g (by rw [Category.assoc]; exact e.w :
    (f ≫ i) ≫ r = g ≫ y)
  have hl : IsPullback f l i t := by
    apply IsPullback.of_bot _ (by exact (pullback.lift_fst _ _ _).symm)
      (IsPullback.of_hasPullback r y)
    rw [show l ≫ pullback.snd r y = g from pullback.lift_snd _ _ _]
    exact e
  have : IsOpenImmersion l := MorphismProperty.of_isPullback hl inferInstance
  have : ConnectedSpace ↥(pullback r y) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
  have : IrreducibleSpace ↥(pullback t j) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace y _ _
      ((IsPullback.of_hasPullback t j).flip.paste_vert (IsPullback.of_hasPullback r y))
  apply open_complement_connected l (pullback.fst t j)
  intro x
  rcases hc (t x) with ⟨z, hz⟩ | hz
  · obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback hl z x hz
    exact Or.inl ⟨w, hw⟩
  rw [Scheme.Pullback.range_fst]
  exact Or.inr hz

theorem overLeft_preconnected : GeoPreconnected (overLeft K R ρ τ h ≫ proj) := by
  have : GeometricallyConnected (BaseChange.structureMorphism K R τ) :=
    MorphismProperty.pullback_snd _ _ (GeneralFibreGlobal.geometricallyConnected K)
  have := affine_irreducible K R τ false
  have := overLeft_open K R ρ τ h
  rw [projection_right, ← Category.assoc]
  apply geo_preconnected _ _ (W')
  intro x
  obtain ⟨i, z, hz⟩ := (RelativeP1.twoChartCover K R ρ).exists_eq (F x)
  change Bool at i
  change H i z = F x at hz
  cases i
  · right
    change x ∈ (W').opensRange
    rw [← far_preimage K R ρ τ h]
    exact ⟨z, hz⟩
  have hc := (IsPullback.of_hasPullback (u) (W false)).paste_horiz
    (IsPullback.of_hasPullback (N) (F)).flip
  rw [near_affine] at hc
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback hc x z hz.symm
  exact Or.inl ⟨w, hw⟩

theorem overRight_preconnected : GeoPreconnected (overRight K R ρ τ h ≫ proj) := by
  have : GeometricallyConnected (p) :=
    MorphismProperty.pullback_snd _ _ (GeneralFibreGlobal.geometricallyConnected K)
  have := affine_irreducible K R ρ false
  have := overRight_open K R ρ τ h
  rw [projection, ← Category.assoc]
  apply geo_preconnected _ _ (W false)
  intro x
  obtain ⟨i, z, hz⟩ := (RelativeP1.twoChartCover K R ρ).exists_eq (N x)
  change Bool at i
  change H i z = N x at hz
  cases i
  · have hc := (IsPullback.of_hasPullback (v) (W')).paste_horiz
      (IsPullback.of_hasPullback (N) (F))
    rw [far_affine] at hc
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback hc x z hz.symm
    exact Or.inl ⟨w, hw⟩
  right
  change x ∈ (W false).opensRange
  rw [← preimage K R ρ false]
  exact ⟨z, hz⟩

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
