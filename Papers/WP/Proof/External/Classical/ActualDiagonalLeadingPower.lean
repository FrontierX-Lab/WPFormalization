import Papers.WP.Proof.External.Classical.ActualLeadingTableDirection

/-! The diagonal difference is the corresponding pure power of the
leading form. The two coordinates may have independent nonnegative speeds. -/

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

def diagonalRanks (a b : ℕ) (f : ℕ → ℕ → ℝ) (i _ : ℕ) := f (a * i) (b * i)

theorem diagonal_step (a b : ℕ) (f : ℕ → ℕ → ℝ) :
    stepX (diagonalRanks a b f) = diagonalRanks a b (direction a b f) := by
  funext i j
  simp only [stepX, diagonalRanks, direction, Pi.sub_apply, translateGrid, Nat.mul_succ,
    Nat.add_comm a (a * i), Nat.add_comm b (b * i)]

theorem LeadingTable.diagonal {f : ℕ → ℕ → ℕ → ℝ} {d : ℕ} {J : R₂ →ₗ[ℝ] ℝ}
    (h : LeadingTable f d J) (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (diagonalRanks a b (f n)) d 0 = J (slope a b ^ d) := by
  induction d generalizing f J with
  | zero =>
    filter_upwards [h 0 0 rfl 0 0] with n hn
    simpa [diagonalRanks, translateGrid, diff] using hn
  | succ d ih =>
    filter_upwards [ih (h.direction a b)] with n hn
    rw [← diff_stepX, diagonal_step, hn, pow_succ]
    rfl


end GradedSections
end WP.NefFoundations
