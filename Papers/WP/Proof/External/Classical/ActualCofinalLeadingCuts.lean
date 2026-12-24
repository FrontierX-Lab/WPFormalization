import Papers.WP.Proof.External.Classical.ActualEulerLeadingComparison

/-! Testing a mixed ray by one leading Hilbert term per direction. -/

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

/-- Each mixed direction can have an independent common line scale.
The factorial factor works in all dimensions, including dimension zero. -/
theorem HilbertBounds.cofinal_leading (h : HilbertBounds q P)
    {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ} (hW : topologicalKrullDim W ≤ ↑d)
    (ht : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ (L M : W.Modules) (a : ℝ),
      HasGeneratedCharts q L ∧ HasGeneratedCharts q M ∧ a ≠ 0 ∧
        LeadingHilbert q P L M I ((m : ℝ) • x + y) y d a) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  apply h.cofinal_cuts hW
  intro N
  obtain ⟨m, hn, L, M, a, hl, hm, ha, hc⟩ := ht N
  have hf : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact ⟨m, hn, L, M, _, hl, hm, mul_ne_zero hf ha, hc.compare⟩

end Bivariate
end WP.NefFoundations
