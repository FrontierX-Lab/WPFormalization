import Papers.WP.Proof.External.Classical.ActualCofinalHilbertCuts

/-! Only a finite triangle of ranks affects a given mixed difference. -/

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

theorem diff_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ → ℝ) (b c : ℕ) :
    diff (∑ i ∈ s, f i) b c = ∑ i ∈ s, diff (f i) b c := by
  have hx (g : ι → ℕ → ℕ → ℝ) :
      stepX (∑ i ∈ s, g i) = ∑ i ∈ s, stepX (g i) := by
    funext i j
    simp only [stepX, Finset.sum_apply, Finset.sum_sub_distrib]
  have hy (g : ι → ℕ → ℕ → ℝ) :
      stepY (∑ i ∈ s, g i) = ∑ i ∈ s, stepY (g i) := by
    funext i j
    simp only [stepY, Finset.sum_apply, Finset.sum_sub_distrib]
  induction b generalizing f with
  | zero =>
    induction c generalizing f with
    | zero => simp only [diff, Function.iterate_zero_apply, Finset.sum_apply]
    | succ c ih =>
      rw [← diff_stepY, hy, ih]
      simp only [diff_stepY]
  | succ b ih =>
    rw [← diff_stepX, hx, ih]
    simp only [diff_stepX]

theorem diff_congr {f g : ℕ → ℕ → ℝ} {b c : ℕ}
    (h : ∀ i j : ℕ, i ≤ b → j ≤ c → f i j = g i j) : diff f b c = diff g b c := by
  induction b generalizing f g with
  | zero =>
    induction c generalizing f g with
    | zero => exact h 0 0 le_rfl le_rfl
    | succ c ih =>
      rw [← diff_stepY, ← diff_stepY g]
      apply ih
      intro i j hi hj
      rw [stepY, stepY, h i j hi (by omega), h i (j + 1) hi (by omega)]
  | succ b ih =>
    rw [← diff_stepX, ← diff_stepX g]
    apply ih
    intro i j hi hj
    rw [stepX, stepX, h i j (by omega) hj, h (i + 1) j (by omega) hj]

open Filter

theorem diff_eventually {f g : ℕ → ℕ → ℕ → ℝ} {b c : ℕ}
    (h : ∀ i j : ℕ, i + j ≤ b + c → ∀ᶠ n : ℕ in atTop, f n i j = g n i j) :
    ∀ᶠ n : ℕ in atTop, diff (f n) b c = diff (g n) b c := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (b + 1),
      ∀ j ∈ Finset.range (c + 1), f n i j = g n i j := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro j hj
    rw [Finset.mem_range] at hi hj
    exact h i j (by omega)
  filter_upwards [hh] with n hn
  exact diff_congr fun i j hi hj => hn i (Finset.mem_range.mpr (by omega)) j
    (Finset.mem_range.mpr (by omega))

end Bivariate
end WP.NefFoundations
