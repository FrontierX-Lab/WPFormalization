import Papers.WP.Proof.External.Classical.ActualEmptySectionFlags

/-! On a curve choose the first divisor in a generating chart. Higher
orders have zero length and are realized by disjoint divisors. -/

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

variable {L : W.Modules} {t : T ⟶ W} {d a m : ℕ}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hl : HasGeneratedCharts q L) (hw : topologicalKrullDim W ≤ ↑d)

include hl hw

theorem curve_section_flag [IsIntegral T] [IsClosedImmersion t]
    (h₁ : TwoLineFlag L L a 0 t) (hd : topologicalKrullDim T ≤ 1) (m : ℕ) :
    ∃ X : SurfacePointCut q, TwoLineFlag L L (a + (m + 1)) 0 X.i ∧
      ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual L) L L t n) (m + 1) 0 = X.rank := by
  let z := genericPoint T
  obtain ⟨V, hz, hv⟩ := hl (t z)
  let _ : Nonempty V := ⟨⟨t z, hz⟩⟩
  have h := hl.cover.pullback t
  obtain ⟨R, i, hc, ⟨e⟩, _, hm⟩ := exists_moving_divisor_in_chart (q := t ≫ q)
    h.frames h.generated (𝟙 T) hd (t ⁻¹ᵁ V) z hz
  have hb : topologicalKrullDim R ≤ 0 := by
    simpa using cartier_dimension_drop i (h.frames.ideal_equations e) (n := 0) (by simpa using hd)
  let _ : IsFinite ((i ≫ t) ≫ q) := actualProperZeroDimensional_isFinite _ hb
  let C : SurfacePointCut q := ⟨R, i ≫ t, inferInstance, inferInstance⟩
  have hr : Set.range C.i ⊆ (V : Set W) := by
    rintro _ ⟨y, rfl⟩
    exact hm ⟨⟨i y, rfl⟩, ⟨y, rfl⟩⟩
  have ht := top_point hl.cover.frames hl.cover.frames hl.cover.frames C m 0 0 0
  have ho := grid_terminal hl hl hl C hv hr
  have hh : ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual L) L L t n) (m + 1) 0 =
      ((if m = 0 then C.rank else 0 : ℕ) : ℝ) := by
    filter_upwards [grid_left hl hl hl hw ho e m 0, ht] with n hn he
    have h₀ (f : ℕ → ℕ → ℝ) : translateGrid 0 0 f = f := by
      funext b c
      simp [translateGrid]
    rw [h₀] at he
    exact hn.symm.trans he
  cases m with
  | zero => exact ⟨C, h₁.left_of_ideal hl.cover.frames e, hh⟩
  | succ m =>
    obtain ⟨X, hX, hx⟩ := empty_curve_flag (q := q) h₁ hl.cover hd m
    refine ⟨X, hX, ?_⟩
    rw [hx]
    simpa using hh


end GradedSections
end WP.NefFoundations
