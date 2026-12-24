import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedStripCriterion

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

theorem conic_cover (x : Y) : x ∈ Set.range (W false) ∨ x ∈ Set.range (W true) ∨
    x ∈ Set.range (q) := by
  obtain ⟨i, z, rfl⟩ := (BaseChange.chartCover K R ρ).exists_eq x
  change Fin 3 at i
  fin_cases i
  · exact .inl ⟨z, rfl⟩
  · exact .inr (.inl ⟨z, rfl⟩)
  exact .inr (.inr ⟨z, rfl⟩)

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

def leftStrip : Strip (proj) where
  source := pullback (v) (W')
  target := Y
  outer := E
  inner := E
  centre := Spec (CommRingCat.of A)
  inclusion := overRight K R ρ τ h
  comparison := u
  ground := p
  pole := W true
  opposite := W false
  node := q
  compat := rfl
  chart := inferInstance
  embeds := overRight_open K R ρ τ h
  node_open := inferInstance
  node_affine := inferInstance
  pole_open := inferInstance
  pole_irr := affine_irreducible K R ρ true
  opposite_irr := affine_irreducible K R ρ false
  cover := conic_cover K R ρ

def rightStrip : Strip (proj) where
  source := pullback (u) (W false)
  target := BaseChange.Fibre K R τ
  outer := E
  inner := E
  centre := Spec (CommRingCat.of (BaseChange.AffineQuotient K R τ))
  inclusion := overLeft K R ρ τ h
  comparison := v
  ground := BaseChange.structureMorphism K R τ
  pole := BaseChange.polynomialChart K R τ true
  opposite := W'
  node := BaseChange.quotientChart K R τ
  compat := (projection_right K R ρ τ h).symm
  chart := inferInstance
  embeds := overLeft_open K R ρ τ h
  node_open := inferInstance
  node_affine := inferInstance
  pole_open := inferInstance
  pole_irr := affine_irreducible K R τ true
  opposite_irr := affine_irreducible K R τ false
  cover := conic_cover K R τ

theorem left_marked (r : R) (t : T) :
    onLeft K R ρ τ h r t ∈ (leftStrip K R ρ τ h).marked := by
  change onLeft K R ρ τ h r t ∈ Set.range (pullback.fst (v) (W')) ∩ (u) ⁻¹' Set.range (W true)
  rw [Scheme.Pullback.range_fst]
  exact ⟨⟨value R (a * r) t, congrArg (fun f => f t) (onLeft_right K R ρ τ h r).symm⟩,
    value R r t, congrArg (fun f => f t) (onLeft_left K R ρ τ h r).symm⟩

theorem right_marked (r : R) (t : T) :
    onRight K R ρ τ h r t ∈ (rightStrip K R ρ τ h).marked := by
  change onRight K R ρ τ h r t ∈ Set.range (pullback.fst (u) (W false)) ∩
    (v) ⁻¹' Set.range (BaseChange.polynomialChart K R τ true)
  rw [Scheme.Pullback.range_fst]
  exact ⟨⟨value R (b * r) t, congrArg (fun f => f t) (onRight_left K R ρ τ h r).symm⟩,
    value R r t, congrArg (fun f => f t) (onRight_right K R ρ τ h r).symm⟩

/-- The same explicitly marked two-conic product is stable over an arbitrary
affine base on the open where the five sections are pairwise disjoint. -/
def stable (ha : IsUnit (a - 1)) (hb : IsUnit (b - 1)) (hab : IsUnit (a * b - 1)) :
    StableMarkedCurveFamily (T) 0 5 where
  prestable := prestable K R ρ τ h ha hb hab
  stable := by
    refine strips_stable _ (leftStrip K R ρ τ h) (rightStrip K R ρ τ h)
      (Scheme.Pullback.range_fst (u) (W false)) (Scheme.Pullback.range_fst (v) (W'))
      (fun x => (covers K R ρ τ h x).symm)
      (left_marked K R ρ τ h 0) (left_marked K R ρ τ h 1) ?_
      (right_marked K R ρ τ h 0) (right_marked K R ρ τ h 1)
    intro t
    change onCentre K R ρ τ h t ∈ Set.range (pullback.fst (v) (W')) ∩
      Set.range (pullback.fst (u) (W false))
    rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
    exact ⟨⟨value R 1 t, congrArg (fun f => f t) (onCentre_right K R ρ τ h).symm⟩,
      value R 1 t, congrArg (fun f => f t) (onCentre_left K R ρ τ h).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
