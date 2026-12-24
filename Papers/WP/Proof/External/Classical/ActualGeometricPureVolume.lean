import Papers.WP.Proof.External.Classical.ActualLeadingRankLimit

/-! The geometric mixed number on a pure axis is the actual asymptotic
leading coefficient of the global sections, multiplied by d factorial. -/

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

def sections (q : W ⟶ Spec (CommRingCat.of K)) (L : W.Modules) (n : ℕ) : ℝ :=
  hilbert q (lineDual L) (unit W) n

variable {L : W.Modules} {d : ℕ}

theorem back_sections (q : W ⟶ Spec (CommRingCat.of K)) (hl : HasUnitFrames L) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, back^[d] (sections q L) n =
      diff (ranks q (lineDual L) L L n) d 0 := by
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [back_row]
  apply diff_congr
  intro b c hbd hc
  have hc' : c = 0 := by omega
  subst c
  have hb : b ≤ n := by omega
  let e := (dual_grid hl L hb 0).some
  exact congrArg (Nat.cast : ℕ → ℝ) (globalIso q e.symm).finrank_eq

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hl : HasGeneratedCharts q L) (hw : topologicalKrullDim W ≤ ↑d)

include hl hw

theorem pure_axis_eventual :
    ∀ᶠ n : ℕ in atTop, back^[d] (sections q L) n = mixedDegree q L L d 0 := by
  filter_upwards [back_sections q hl.cover.frames d,
    mixedDegree_origin hl hl hl hw (Nat.add_zero d)] with n h₁ h₂
  exact h₁.trans h₂

theorem pure_volume :
    Tendsto (fun n : ℕ => sections q L n / (n : ℝ) ^ d) atTop
      (𝓝 ((mixedDegree q L L d 0 : ℝ) / d.factorial)) :=
  limit_of_back (pure_axis_eventual hl hw)


end GradedSections
end WP.NefFoundations
