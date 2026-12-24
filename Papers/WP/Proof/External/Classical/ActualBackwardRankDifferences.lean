import Papers.WP.Proof.External.Classical.ActualCofinalPureSamples

/-! Backward differences of scalar sequences agree with the mixed table
on an axis. The d-th difference of the leading monomial is d! times its
coefficient once the truncation point is behind all entries. -/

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
open scoped Topology

def back (f : ℕ → ℝ) (n : ℕ) := f n - f (n - 1)

def row (f : ℕ → ℝ) (n b _ : ℕ) := f (n - b)

theorem back_row (f : ℕ → ℝ) (d n : ℕ) : back^[d] f n = diff (row f n) d 0 := by
  induction d generalizing f with
  | zero => simp [row, diff]
  | succ d ih =>
    have h : row (back f) n = stepX (row f n) := by
      funext i j
      simp [row, stepX, back, Nat.sub_sub]
    rw [Function.iterate_succ_apply, ih, h, diff_stepX]

theorem back_sub (f g : ℕ → ℝ) (d n : ℕ) :
    back^[d] (f - g) n = back^[d] f n - back^[d] g n := by
  rw [back_row, back_row, back_row, ← diff_sub]
  rfl

theorem back_monomial (a : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, back^[d] (fun i => a * (i : ℝ) ^ d) n = (d.factorial : ℝ) * a := by
  filter_upwards [eventually_ge_atTop d] with n hn
  let J := a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have h : diff (row (fun i => a * (i : ℝ) ^ d) n) d 0 =
      diff (powerTable J n 1 0 d) d 0 := by
    apply diff_congr
    intro b c hc
    have hb : b ≤ n := by omega
    simp [J, powerTable, row, Nat.cast_sub hb]
  rw [back_row, h, diff_power J n 1 0 (Nat.add_zero d) d le_rfl]
  simp [J]


end GradedSections
end WP.NefFoundations
