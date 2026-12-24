import Papers.WP.Proof.External.Classical.ActualDirectionalDifferences

/-! Taking one mixed step contracts the leading degree functional with
the corresponding linear form. Only pointwise eventual equality is used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

theorem eventually_telescope {f : ℕ → ℕ → ℝ} {z : ℝ}
    (h : ∀ i, ∀ᶠ n : ℕ in atTop, f n i - f n (i + 1) = z) (p a : ℕ) :
    ∀ᶠ n : ℕ in atTop, f n p - f n (p + a) = (a : ℝ) * z := by
  induction a with
  | zero => simp
  | succ a ih =>
    filter_upwards [ih, h (p + a)] with n hn he
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith

def LeadingTable (f : ℕ → ℕ → ℕ → ℝ) (d : ℕ) (J : R₂ →ₗ[ℝ] ℝ) : Prop :=
  ∀ x y : ℕ, x + y = d → ∀ p r, ∀ᶠ n : ℕ in atTop,
    diff (translateGrid p r (f n)) x y = J (X₁ ^ x * X₂ ^ y)

def slope (a b : ℕ) : R₂ := (a : ℝ) • X₁ + (b : ℝ) • X₂

def multiply (J : R₂ →ₗ[ℝ] ℝ) (z : R₂) : R₂ →ₗ[ℝ] ℝ :=
  J.comp (LinearMap.mulRight ℝ z)

theorem LeadingTable.direction {f : ℕ → ℕ → ℕ → ℝ} {d : ℕ} {J : R₂ →ₗ[ℝ] ℝ}
    (h : LeadingTable f (d + 1) J) (a b : ℕ) :
    LeadingTable (fun n => direction a b (f n)) d (multiply J (slope a b)) := by
  intro x y hxy p r
  have hx := eventually_telescope (f := fun n i => diff (translateGrid i r (f n)) x y)
    (z := J (X₁ ^ (x + 1) * X₂ ^ y))
    (fun i => (h (x + 1) y (by omega) i r).mono fun n hn =>
      (axis_left (f n) i r x y).trans hn) p a
  have hy := eventually_telescope (f := fun n i => diff (translateGrid (p + a) i (f n)) x y)
    (z := J (X₁ ^ x * X₂ ^ (y + 1)))
    (fun i => (h x (y + 1) (by omega) (p + a) i).mono fun n hn =>
      (axis_right (f n) (p + a) i x y).trans hn) r b
  filter_upwards [hx, hy] with n hn he
  rw [diff_direction]
  change _ = J (X₁ ^ x * X₂ ^ y * slope a b)
  rw [slope, mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, show X₁ ^ x * X₂ ^ y * X₁ = X₁ ^ (x + 1) * X₂ ^ y by ring,
    mul_assoc, ← pow_succ]
  linarith


end GradedSections
end WP.NefFoundations
