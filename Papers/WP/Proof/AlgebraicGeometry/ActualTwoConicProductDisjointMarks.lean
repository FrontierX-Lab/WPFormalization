import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductMarkSeparation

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

theorem left_pair :
    Disjoint (Set.range (onLeft K R ρ τ h 0)) (Set.range (onLeft K R ρ τ h 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  apply value_apart R (show IsUnit ((0 : R) - 1) by simp) x y
  apply (W true).isOpenEmbedding.injective
  change (value R 0 ≫ W true) x = (value R 1 ≫ W true) y
  rw [← onLeft_left K R ρ τ h, ← onLeft_left K R ρ τ h]
  exact congrArg (u) hy.symm

theorem right_pair :
    Disjoint (Set.range (onRight K R ρ τ h 0)) (Set.range (onRight K R ρ τ h 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  apply value_apart R (show IsUnit ((0 : R) - 1) by simp) x y
  let w := BaseChange.polynomialChart K R τ true
  apply w.isOpenEmbedding.injective
  change (value R 0 ≫ w) x = (value R 1 ≫ w) y
  unfold w
  rw [← onRight_right K R ρ τ h, ← onRight_right K R ρ τ h]
  exact congrArg (v) hy.symm

/-- The three excluded divisors are exactly the collision tests needed for
the five sections in this chart. -/
theorem disjoint (ha : IsUnit (a - 1)) (hb : IsUnit (b - 1)) (hab : IsUnit (a * b - 1)) :
    Pairwise fun i j => Disjoint (Set.range (marks K R ρ τ h i))
      (Set.range (marks K R ρ τ h j)) := by
  have ht (i j : Fin 5) (hij : i < j) :
      Disjoint (Set.range (marks K R ρ τ h i)) (Set.range (marks K R ρ τ h j)) := by
    have impossible {x y : Fin 5} (h : x < y) (k : ¬x < y) : False := k h
    fin_cases i <;> fin_cases j <;> try exact False.elim (impossible hij (by decide))
    · exact left_pair K R ρ τ h
    · exact apart_left K R ρ τ h ha 0 (Or.inl rfl)
    · exact apart_tails K R ρ τ h (r := 0) (s := 0) (by simp)
    · exact apart_tails K R ρ τ h (r := 0) (s := 1) (by simp)
    · exact apart_left K R ρ τ h ha 1 (Or.inr rfl)
    · exact apart_tails K R ρ τ h (r := 1) (s := 0) (by simp)
    · exact apart_tails K R ρ τ h (r := 1) (s := 1) (by simpa only [mul_one] using hab)
    · exact (apart_right K R ρ τ h hb 0 (Or.inl rfl)).symm
    · exact (apart_right K R ρ τ h hb 1 (Or.inr rfl)).symm
    exact right_pair K R ρ τ h
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ht i j hlt
  exact (ht j i hgt).symm

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
