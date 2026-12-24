import Papers.WP.Proof.External.Classical.ActualMixedTerminalTriple

/-! Top mixed differences of actual spaces of sections give scaled
interpolating Cartier slices, without requiring higher cohomology data. -/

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


include ha hl hm hw in
theorem scaled_cut_of_three {k : ℕ} (hk : 1 ≤ k) (hd : k < d)
    {μ : ℕ → ℝ} {r : ℝ} (hr : r ≠ 0) (hμ : μ k ≠ 0)
    (hc : ∀ i, i ≤ d → ∀ᶠ n : ℕ in atTop,
      diff (ranks q (lineDual A) L M n) (d - i) i = r * μ i) :
    ScaledInterpolatingCartierSlice K μ k := by
  let a := d - (k + 1)
  let b := k - 1
  have h₁ : ∀ᶠ n : ℕ in atTop,
      diff (ranks q (lineDual A) L M n) (a + 1 + 1) b = r * μ (k - 1) := by
    rw [show a + 1 + 1 = d - (k - 1) by unfold a; omega]
    exact hc _ (by omega)
  have h₂ : ∀ᶠ n : ℕ in atTop,
      diff (ranks q (lineDual A) L M n) (a + 1) (b + 1) = r * μ k := by
    rw [show a + 1 = d - k by unfold a; omega, show b + 1 = k by unfold b; omega]
    exact hc _ hd.le
  have h₃ : ∀ᶠ n : ℕ in atTop,
      diff (ranks q (lineDual A) L M n) a (b + 1 + 1) = r * μ (k + 1) := by
    rw [show b + 1 + 1 = k + 1 by unfold b; omega]
    exact hc _ hd
  have hn : ∀ᶠ n : ℕ in atTop, diff (ranks q (lineDual A) L M n) (a + 1) (b + 1) ≠ 0 :=
    h₂.mono fun _ h => h.symm ▸ mul_ne_zero hr hμ
  obtain ⟨T, t, ct, it, f, ht⟩ := integral_difference_flag ha hl hm hw a b 0 0
    (by unfold a b; omega) hn
  have ht' := f.above_curve ha hl hm hw (x := 0) (y := 0) hn
  obtain ⟨R, i, ir, ci, _, ⟨di⟩, hi⟩ :=
    IntegralSectionsAboveCurve.cut hl.integral_sections (q := q) (t := t) (n := 1) ht' ht
  obtain ⟨S, j, isS, cj, _, ⟨dj⟩, hj⟩ :=
    IntegralSectionsAboveCurve.cut hm.integral_sections (q := q) (t := t) (n := 1) ht' ht
  have fi := f.left ha hl hm hw (grid_integral ha hl hm (i ≫ t) hw) di
  have fj := f.right ha hl hm hw (grid_integral ha hl hm (j ≫ t) hw) dj
  obtain ⟨X, Y, Z, hx, hy, hz, hu⟩ := terminal_triple ha hl hm hw (by simpa using hi)
    (by simpa using hj) di dj fi fj h₁ h₂ h₃
  exact ⟨T, t ≫ q, inferInstance, X, Y, Z, r, hr, hx, hy, hz, fun _ => hu⟩

end GradedSections
end WP.NefFoundations
