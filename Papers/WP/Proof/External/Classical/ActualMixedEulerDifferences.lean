import Papers.WP.Proof.External.Classical.ActualFiniteTopDegreeCuts

/-! Mixed degrees are iterated differences of negative twists. -/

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


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

def stepX (f : ℕ → ℕ → ℝ) (b c : ℕ) : ℝ := f b c - f (b + 1) c

def stepY (f : ℕ → ℕ → ℝ) (b c : ℕ) : ℝ := f b c - f b (c + 1)

theorem step_commute : Function.Commute stepX stepY := by
  intro f
  funext b c
  unfold stepX stepY
  ring

def diff (f : ℕ → ℕ → ℝ) (b c : ℕ) : ℝ := stepX^[b] (stepY^[c] f) 0 0

theorem diff_stepX (f : ℕ → ℕ → ℝ) (b c : ℕ) :
    diff (stepX f) b c = diff f (b + 1) c := by
  rw [diff, diff, Function.iterate_succ_apply, step_commute.iterate_right c f]

theorem diff_stepY (f : ℕ → ℕ → ℝ) (b c : ℕ) :
    diff (stepY f) b c = diff f b (c + 1) := by
  rw [diff, diff, Function.iterate_succ_apply]

theorem diff_zero (b c : ℕ) : diff 0 b c = 0 := by
  have hx : stepX 0 = 0 := by funext i j; simp [stepX]
  have hy : stepY 0 = 0 := by funext i j; simp [stepY]
  rw [diff, Function.iterate_fixed hy, Function.iterate_fixed hx]
  rfl

end Bivariate
end WP.NefFoundations
