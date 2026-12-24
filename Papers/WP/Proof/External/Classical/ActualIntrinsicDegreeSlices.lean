import Papers.WP.Proof.External.Classical.ActualIntrinsicMixedDegree

/-! A common scale on the intrinsic mixed degrees suffices for the
surface slices. There is no Hilbert polynomial assumption. -/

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

variable {L M A : W.Modules} {d : ℕ} {R S : Scheme.{0}} {t : T ⟶ W} {i : R ⟶ T}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (ha : HasGeneratedCharts q A) (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hw : topologicalKrullDim W ≤ ↑d)


include hl hm hw in
theorem scaled_cut_of_mixed {k : ℕ} (hk : 1 ≤ k) (hd : k < d)
    {μ : ℕ → ℝ} {r : ℝ} (hr : r ≠ 0) (hμ : μ k ≠ 0)
    (hc : ∀ i, i ≤ d → (mixedDegree q L M (d - i) i : ℝ) = r * μ i) :
    ScaledInterpolatingCartierSlice K μ k := by
  apply scaled_cut_of_three hm hl hm hw hk hd hr hμ
  intro i hi
  rw [← hc i hi]
  exact mixedDegree_origin hm hl hm hw (Nat.sub_add_cancel hi)

include hl hm hw in
theorem intrinsic_cut {k : ℕ} (hk : 1 ≤ k) (hd : k < d)
    (hz : mixedDegree q L M (d - k) k ≠ 0) :
    ScaledInterpolatingCartierSlice K (fun i => mixedDegree q L M (d - i) i) k :=
  scaled_cut_of_mixed hl hm hw hk hd one_ne_zero (Nat.cast_ne_zero.mpr hz)
    (fun _ _ => (one_mul _).symm)

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}

include hw in
theorem cofinal_of_mixed
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s))
    (hc : ∀ m s, 0 < s → HasGeneratedCharts q (ray L M m s) →
      HasGeneratedCharts q (ray L M 0 s) →
      ∃ r : ℝ, r ≠ 0 ∧ ∀ i, i ≤ d →
        (mixedDegree q (ray L M m s) (ray L M 0 s) (d - i) i : ℝ) =
          r * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  intro N
  obtain ⟨m, hn, s, hs, h₁, h₂⟩ := synchronize_rays hl hm g hg N
  obtain ⟨r, hr, h⟩ := hc m s hs h₁ h₂
  exact ⟨m, hn, fun _ hk hd hz => scaled_cut_of_mixed h₁ h₂ hw hk hd hr hz h⟩


end GradedSections
end WP.NefFoundations
