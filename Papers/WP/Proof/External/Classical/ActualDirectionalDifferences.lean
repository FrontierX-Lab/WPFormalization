import Papers.WP.Proof.External.Classical.ActualIntrinsicDegreeSlices

/-! Directional differences telescope into the two axis directions. -/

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

theorem diff_sub (f g : ℕ → ℕ → ℝ) (x y : ℕ) :
    diff (f - g) x y = diff f x y - diff g x y := by
  induction x generalizing f g with
  | zero =>
    induction y generalizing f g with
    | zero => rfl
    | succ y ih =>
      have h : stepY (f - g) = stepY f - stepY g := by
        funext i j
        simp only [stepY, Pi.sub_apply]
        ring
      rw [← diff_stepY, h, ih, diff_stepY, diff_stepY]
  | succ x ih =>
    have h : stepX (f - g) = stepX f - stepX g := by
      funext i j
      simp only [stepX, Pi.sub_apply]
      ring
    rw [← diff_stepX, h, ih, diff_stepX, diff_stepX]

theorem axis_left (f : ℕ → ℕ → ℝ) (p r x y : ℕ) :
    diff (translateGrid p r f) x y - diff (translateGrid (p + 1) r f) x y =
      diff (translateGrid p r f) (x + 1) y := by
  rw [← diff_sub, ← diff_stepX]
  congr 1
  funext i j
  simp only [Pi.sub_apply, stepX, translateGrid, show p + 1 + i = p + (i + 1) by omega]

theorem axis_right (f : ℕ → ℕ → ℝ) (p r x y : ℕ) :
    diff (translateGrid p r f) x y - diff (translateGrid p (r + 1) f) x y =
      diff (translateGrid p r f) x (y + 1) := by
  rw [← diff_sub, ← diff_stepY]
  congr 1
  funext i j
  simp only [Pi.sub_apply, stepY, translateGrid, show r + 1 + j = r + (j + 1) by omega]

def direction (a b : ℕ) (f : ℕ → ℕ → ℝ) := f - translateGrid a b f

theorem diff_direction (a b p r x y : ℕ) (f : ℕ → ℕ → ℝ) :
    diff (translateGrid p r (direction a b f)) x y =
      diff (translateGrid p r f) x y - diff (translateGrid (p + a) (r + b) f) x y := by
  rw [← diff_sub]
  congr 1
  funext i j
  simp only [Pi.sub_apply, translateGrid, direction, ← Nat.add_assoc, Nat.add_comm a p,
    Nat.add_comm b r]


end GradedSections
end WP.NefFoundations
