import Papers.WP.Proof.External.Classical.ActualTwoTermRestrictionBounds

/-! A quadratic lower bound from the positive axis and the second self-intersection. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    {A B C : T.Modules}

local notation "H" => actualNativeAffineModuleCohomology q

variable (S D : ℕ → T.Modules) {Z : SurfacePointCut q}
    (col : ∀ j, RestrictionSequence (S j) (S (j + 1)) (D (j + 1)))
    (yy : ∀ j, RestrictionSequence (D j) (D (j + 1)) (pointSheaf Z))
    (h₀ : LowFinite q (S 0)) (d₀ : CurveFinite q (D 0))
    (hz : ∀ j, Subsingleton (actualNativeAffineModuleCohomology q (D (j + 1)) 2))

set_option maxHeartbeats 400000 in
-- Compare the two actual sheaf ranks in the point exact sequence.
include col yy h₀ d₀ hz in
/-- The initial surface contributes a constant term. Each restriction
contributes at least the Euler characteristic of its curve twist. -/
theorem positive_sections_lower (n : ℕ) :
    LowFinite q (S n) ∧
    2 * lowEuler q (S 0) + 2 * n * lowEuler q (D 0) +
      (Z.rank : ℝ) * n * (n + 1 : ℝ) ≤ 2 * (Module.finrank K (H (S n) 0) : ℝ) := by
  have hd (j : ℕ) : CurveFinite q (D j) := by
    induction j with
    | zero => exact d₀
    | succ j ih =>
      exact CurveFinite.pointStep (q := q) (A := D j) (B := D (j + 1))
        (C := Z) ih (yy j) (hz j)
  have he (j : ℕ) : lowEuler q (D j) = lowEuler q (D 0) + (j : ℝ) * (Z.rank : ℝ) := by
    induction j with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero]
    | succ j ih =>
      have h : lowEuler q (D (j + 1)) = lowEuler q (D j) + Z.rank :=
        ((yy j).point (hd j) (hd (j + 1))).euler
      rw [h, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hs (j : ℕ) : LowFinite q (S j) ∧
      2 * lowEuler q (S 0) + 2 * j * lowEuler q (D 0) +
      (Z.rank : ℝ) * j * (j + 1 : ℝ) ≤ 2 * lowEuler q (S j) := by
    induction j with
    | zero => exact ⟨h₀, by simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, le_refl]⟩
    | succ j ih =>
      have h := (col j).low_euler_le ih.1 (hd (j + 1))
      rw [he, Nat.cast_add, Nat.cast_one] at h
      refine ⟨(col j).low_forward ih.1 (hd (j + 1)), ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [ih.2, h]
  exact ⟨(hs n).1, (hs n).2.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Nat.cast_nonneg _)) zero_le_two)⟩

end WP.NefFoundations.NativeCuts
