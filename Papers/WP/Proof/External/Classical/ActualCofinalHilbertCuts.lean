import Papers.WP.Proof.External.Classical.ActualHilbertTopDifferences

/-! The final comparison uses only ranks of global sections on the single
ambient scheme. No Euler functional is an input to this theorem. -/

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

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    {P : W.Modules}

theorem HilbertBounds.slice (h : HilbertBounds q P)
    (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    {μ : ℕ → ℝ} {r : ℝ} {d k : ℕ}
    (hcmp : ∀ i, i ≤ d → ∀ᶠ n : ℕ in Filter.atTop,
      diff (ranks q P L M n) (d - i) i = r * μ i)
    (hr : r ≠ 0) (hW : topologicalKrullDim W ≤ ↑d)
    (hk : 1 ≤ k) (hd : k < d) (hz : μ k ≠ 0) :
    ScaledInterpolatingCartierSlice K μ k := by
  obtain ⟨J⟩ := tail_exists
  apply (J.mixed h hl.cover.frames hm.cover.frames).slice hl hm _ hr hW hk hd hz
  exact fun i hi => J.top_value (hcmp i hi)

/-- Sufficiently high twists may depend on both the direction and the
degree index. No uniformity across the infinitely many rows is necessary. -/
theorem HilbertBounds.cofinal_cuts (h : HilbertBounds q P)
    {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ} (hW : topologicalKrullDim W ≤ ↑d)
    (ht : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ (L M : W.Modules) (r : ℝ),
      HasGeneratedCharts q L ∧ HasGeneratedCharts q M ∧ r ≠ 0 ∧
        ∀ i, i ≤ d → ∀ᶠ n : ℕ in Filter.atTop, diff (ranks q P L M n) (d - i) i =
          r * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  intro N
  obtain ⟨m, hn, L, M, r, hl, hm, hr, hcmp⟩ := ht N
  exact ⟨m, hn, fun _ hk hd hz => h.slice hl hm hcmp hr hW hk hd hz⟩

end Bivariate
end WP.NefFoundations
