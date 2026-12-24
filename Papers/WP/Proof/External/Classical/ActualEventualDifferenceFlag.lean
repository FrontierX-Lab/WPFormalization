import Papers.WP.Proof.External.Classical.ActualIntegralGridCurveStop

/-! Carry the actual mixed ranks along the chosen integral flag.
The twist threshold may depend on the flag and on the difference order. -/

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


def RecordsDifferences (q : W ⟶ Spec (CommRingCat.of K)) (A L M : W.Modules)
    (t : T ⟶ W) (a b : ℕ) : Prop :=
  ∀ x y : ℕ, ∀ᶠ n : ℕ in atTop,
    diff (flagRanks q (lineDual A) L M t n) x y =
      diff (ranks q (lineDual A) L M n) (a + x) (b + y)

variable {a b : ℕ} [IsClosedImmersion t] [IsIntegral T] [IsClosedImmersion i]

include ha hl hm hw

omit [IsIntegral W] in
theorem RecordsDifferences.left (h : RecordsDifferences q A L M t a b)
    (ho : GridOnto q (lineDual A) L M (i ≫ t))
    (e : (Scheme.Modules.pullback t).obj L ≅ ideal i) :
    RecordsDifferences q A L M (i ≫ t) (a + 1) b := by
  intro x y
  filter_upwards [grid_left ha hl hm hw ho e x y, h (x + 1) y] with n hn h'
  rw [hn, h', show a + 1 + x = a + (x + 1) by omega]

omit [IsIntegral W] in
theorem RecordsDifferences.right (h : RecordsDifferences q A L M t a b)
    (ho : GridOnto q (lineDual A) L M (i ≫ t))
    (e : (Scheme.Modules.pullback t).obj M ≅ ideal i) :
    RecordsDifferences q A L M (i ≫ t) a (b + 1) := by
  intro x y
  filter_upwards [grid_right ha hl hm hw ho e x y, h x (y + 1)] with n hn h'
  rw [hn, h', show b + 1 + y = b + (y + 1) by omega]

theorem RecordsDifferences.above_curve (h : RecordsDifferences q A L M t a b)
    {x y : ℕ} (hn : ∀ᶠ n : ℕ in atTop,
      diff (ranks q (lineDual A) L M n) (a + (x + 1)) (b + (y + 1)) ≠ 0) :
    1 < topologicalKrullDim T := by
  by_contra! hd
  obtain ⟨n, h₁, h₂, h₃⟩ :=
    ((curve_step_zero (t := t) ha hl hm hw hd x y).and ((h (x + 1) (y + 1)).and hn)).exists
  exact h₃ (h₂.symm.trans h₁)

end GradedSections
end WP.NefFoundations
