import Papers.WP.Proof.External.Classical.ActualEventualDifferenceFlag

/-! A nonzero eventual mixed difference selects an integral surface,
together with all eventual mixed differences of its actual restrictions. -/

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
theorem integral_difference_flag (a b x y : ℕ) (he : a + b + (x + y + 2) = d)
    (hn : ∀ᶠ n : ℕ in atTop,
      diff (ranks q (lineDual A) L M n) (a + (x + 1)) (b + (y + 1)) ≠ 0) :
    ∃ (T : Scheme.{0}) (t : T ⟶ W), IsClosedImmersion t ∧ IsIntegral T ∧
      RecordsDifferences q A L M t a b ∧
      topologicalKrullDim T ≤ ↑(x + y + 2) := by
  induction a generalizing x y with
  | zero =>
    induction b generalizing x y with
    | zero =>
      refine ⟨W, 𝟙 W, inferInstance, inferInstance, ?_, ?_⟩
      · intro i j
        exact Eventually.of_forall fun n => by rw [flagRanks_id, zero_add, zero_add]
      · rwa [show x + y + 2 = d by omega]
    | succ b ih =>
      obtain ⟨T, t, ht, it, h, hv⟩ := ih x (y + 1) (by omega)
        (by rw [show b + (y + 1 + 1) = b + 1 + (y + 1) by omega]; exact hn)
      rw [show x + (y + 1) + 2 = x + y + 2 + 1 by omega] at hv
      have hd := h.above_curve ha hl hm hw (x := x) (y := y + 1)
        (by rw [show b + (y + 1 + 1) = b + 1 + (y + 1) by omega]; exact hn)
      obtain ⟨R, i, hi, hc, _, ⟨e⟩, hr⟩ :=
        IntegralSectionsAboveCurve.cut hm.integral_sections (q := q) (t := t) hd hv
      exact ⟨R, i ≫ t, inferInstance, hi,
        h.right ha hl hm hw (grid_integral ha hl hm _ hw) e, hr⟩
  | succ a ih =>
    obtain ⟨T, t, ht, it, h, hv⟩ := ih (x + 1) y (by omega)
      (by rw [show a + (x + 1 + 1) = a + 1 + (x + 1) by omega]; exact hn)
    rw [show x + 1 + y + 2 = x + y + 2 + 1 by omega] at hv
    have hd := h.above_curve ha hl hm hw (x := x + 1) (y := y)
      (by rw [show a + (x + 1 + 1) = a + 1 + (x + 1) by omega]; exact hn)
    obtain ⟨R, i, hi, hc, _, ⟨e⟩, hr⟩ :=
      IntegralSectionsAboveCurve.cut hl.integral_sections (q := q) (t := t) hd hv
    exact ⟨R, i ≫ t, inferInstance, hi,
      h.left ha hl hm hw (grid_integral ha hl hm _ hw) e, hr⟩

end GradedSections
end WP.NefFoundations
