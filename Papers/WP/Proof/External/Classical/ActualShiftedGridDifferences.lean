import Papers.WP.Proof.External.Classical.ActualSectionRanksWithoutVanishing

/-! Mixed differences through a divisor, with arbitrary starting twists. -/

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


def translateGrid (p r : ℕ) (f : ℕ → ℕ → ℝ) (b c : ℕ) := f (p + b) (r + c)

include ha hl hm
variable {t : T ⟶ W} [IsIntegral T] [IsClosedImmersion t]
    {i : R ⟶ T} [IsClosedImmersion i]
    (h : GridOnto q (lineDual A) L M (i ≫ t))

include hw
omit [IsIntegral W]

include h

theorem shifted_left (e : (Scheme.Modules.pullback t).obj L ≅ ideal i) (p r x y : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (translateGrid p r (flagRanks q (lineDual A) L M (i ≫ t) n)) x y =
      diff (translateGrid p r (flagRanks q (lineDual A) L M t n)) (x + 1) y := by
  have he : ∀ᶠ n : ℕ in atTop,
      diff (translateGrid p r (flagRanks q (lineDual A) L M (i ≫ t) n)) x y =
      diff (stepX (translateGrid p r (flagRanks q (lineDual A) L M t n))) x y := by
    apply diff_eventually (g := fun n =>
      stepX (translateGrid p r (flagRanks q (lineDual A) L M t n)))
    intro b c _
    let u := (grid L M (p + b) (r + c)).mapIso (ideal_step hl.cover.frames e).some ≪≫
      (grid_stepX L M (directUnit t) (p + b) (r + c)).some
    filter_upwards [grid_onto_cut t i ha.cover.frames.dual hl.cover.frames hm.cover.frames h
      (p + b) (r + c) (grid_finite ha hl hm hw (p + b) (r + c))] with n hn
    rw [hilbert_iso q (lineDual A) u] at hn
    simp only [stepX, translateGrid, ← Nat.add_assoc]
    exact hn
  exact he.mono fun n hn => hn.trans (diff_stepX _ x y)

theorem shifted_right (e : (Scheme.Modules.pullback t).obj M ≅ ideal i) (p r x y : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (translateGrid p r (flagRanks q (lineDual A) L M (i ≫ t) n)) x y =
      diff (translateGrid p r (flagRanks q (lineDual A) L M t n)) x (y + 1) := by
  have he : ∀ᶠ n : ℕ in atTop,
      diff (translateGrid p r (flagRanks q (lineDual A) L M (i ≫ t) n)) x y =
      diff (stepY (translateGrid p r (flagRanks q (lineDual A) L M t n))) x y := by
    apply diff_eventually (g := fun n =>
      stepY (translateGrid p r (flagRanks q (lineDual A) L M t n)))
    intro b c _
    let u := (grid L M (p + b) (r + c)).mapIso (ideal_step hm.cover.frames e).some
    filter_upwards [grid_onto_cut t i ha.cover.frames.dual hl.cover.frames hm.cover.frames h
      (p + b) (r + c) (grid_finite ha hl hm hw (p + b) (r + c))] with n hn
    rw [hilbert_iso q (lineDual A) u] at hn
    simp only [stepY, translateGrid, ← Nat.add_assoc]
    exact hn
  exact he.mono fun n hn => hn.trans (diff_stepY _ x y)

end GradedSections
end WP.NefFoundations
