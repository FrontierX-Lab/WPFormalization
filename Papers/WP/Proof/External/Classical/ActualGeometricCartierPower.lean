import Papers.WP.Proof.External.Classical.ActualCartierCurveLeading

/-! The Cartier restriction formula for a single generated line computes
its geometric top number and its asymptotic section volume. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B] {x : B} {J : CartierPairing B q}
    {L : W.Modules} {t : T ⟶ W} {R S : Scheme.{0}} {d : ℕ}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hl : HasGeneratedCharts q L) (hx : J.represents L x)
    (hw : topologicalKrullDim W ≤ ↑d)

include hl hx hw

theorem axis_closed (t : T ⟶ W) [IsIntegral T] [IsClosedImmersion t]
    {m : ℕ} (ht : topologicalKrullDim T ≤ ↑m) :
    ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual L) L L t n) m 0 =
      J.integral t (x ^ m) := by
  induction m generalizing T with
  | zero =>
    let _ : IsFinite (t ≫ q) := actualProperZeroDimensional_isFinite _ (by simpa using ht)
    rw [pow_zero, J.unit]
    exact Eventually.of_forall (hilbert_point q hl.cover.frames.dual t)
  | succ m ih =>
    rcases lt_or_ge 1 (topologicalKrullDim T) with hg | hc
    · obtain ⟨R, i, ir, ci, hi, ⟨e⟩, hr⟩ :=
        IntegralSectionsAboveCurve.cut hl.integral_sections (q := q) (t := t) hg ht
      have ho := grid_integral hl hl hl (i ≫ t) hw
      filter_upwards [grid_left hl hl hl hw ho e m 0, ih (i ≫ t) hr] with n hn he
      rw [← hn, he, hx t i hi ⟨e⟩, pow_succ']
    · exact axis_on_curve hl hx hw hc m

theorem intrinsic_of_cartier :
    (mixedDegree q L L d 0 : ℝ) = J.integral (𝟙 W) (x ^ d) := by
  obtain ⟨n, ha, hb⟩ := ((axis_closed hl hx hw (𝟙 W) hw).and
    (mixedDegree_origin hl hl hl hw (Nat.add_zero d))).exists
  rw [flagRanks_id] at ha
  exact hb.symm.trans ha

theorem volume_of_cartier :
    Tendsto (fun n : ℕ => sections q L n / (n : ℝ) ^ d) atTop
      (𝓝 (J.integral (𝟙 W) (x ^ d) / d.factorial)) := by
  rw [← intrinsic_of_cartier hl hx hw]
  exact pure_volume hl hw


end GradedSections
end WP.NefFoundations
