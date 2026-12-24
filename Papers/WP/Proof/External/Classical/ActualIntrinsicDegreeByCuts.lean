import Papers.WP.Proof.External.Classical.ActualPureFlagsOnCurves

/-! A pure top number is the length of an actual scheme-theoretic
Cartier flag. This does not require a pairing on closed subschemes. -/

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

theorem pure_flag (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T]
    (h : TwoLineFlag L L a 0 t) {m : ℕ} (ht : topologicalKrullDim T ≤ ↑m) :
    ∃ C : SurfacePointCut q, TwoLineFlag L L (a + m) 0 C.i ∧
      ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual L) L L t n) m 0 = C.rank := by
  induction m generalizing T a with
  | zero =>
    let _ : IsFinite (t ≫ q) := actualProperZeroDimensional_isFinite _ (by simpa using ht)
    exact ⟨⟨T, t, inferInstance, inferInstance⟩, h,
      Eventually.of_forall (hilbert_point q hl.cover.frames.dual t)⟩
  | succ m ih =>
    rcases lt_or_ge 1 (topologicalKrullDim T) with hg | hc
    · obtain ⟨R, i, ir, ci, _, ⟨e⟩, hr⟩ :=
        IntegralSectionsAboveCurve.cut hl.integral_sections (q := q) (t := t) hg ht
      have ho := grid_integral hl hl hl (i ≫ t) hw
      obtain ⟨C, hC, h₁⟩ := ih (i ≫ t) (h.left_of_ideal hl.cover.frames e) hr
      rw [show a + 1 + m = a + (m + 1) by omega] at hC
      refine ⟨C, hC, ?_⟩
      filter_upwards [grid_left hl hl hl hw ho e m 0, h₁] with n hn he
      exact hn.symm.trans he
    · exact curve_section_flag hl hw h hc m

theorem pure_degree_cut :
    ∃ C : SurfacePointCut q, TwoLineFlag L L d 0 C.i ∧
      (actualProperCycleDegree q C.cycle : ℝ) = mixedDegree q L L d 0 := by
  obtain ⟨C, hC, he⟩ := pure_flag hl hw (𝟙 W) TwoLineFlag.nil hw
  rw [Nat.zero_add] at hC
  obtain ⟨n, ha, hb⟩ := (he.and (mixedDegree_origin hl hl hl hw (Nat.add_zero d))).exists
  rw [flagRanks_id] at ha
  refine ⟨C, hC, ?_⟩
  rw [C.degree_eq, Int.cast_natCast, ← ha, hb]


end GradedSections
end WP.NefFoundations
