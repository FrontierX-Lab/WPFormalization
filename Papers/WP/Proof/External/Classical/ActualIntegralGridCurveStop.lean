import Papers.WP.Proof.External.Classical.ActualMixedDifferenceSteps

/-! On a curve a moved divisor can be put inside a single generating
chart. A further difference of the finite scheme then vanishes. -/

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


omit [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W] in
theorem finite_step_zero (P : W.Modules) (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (C : SurfacePointCut q) (n : ℕ) :
    stepY (flagRanks q P L M C.i n) = 0 := by
  funext b c
  apply sub_eq_zero.mpr
  let e := (point_grid_iso C hl hm b c).some ≪≫ (point_grid_iso C hl hm b (c + 1)).some.symm
  exact congrFun (hilbert_iso q P e) n

variable [IsClosedImmersion t] [IsIntegral T]

include ha hl hm hw in
theorem curve_step_zero (hd : topologicalKrullDim T ≤ 1) (x y : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (flagRanks q (lineDual A) L M t n) (x + 1) (y + 1) = 0 := by
  let z := genericPoint T
  obtain ⟨V, hz, hv⟩ := ha (t z)
  let _ : Nonempty V := ⟨⟨t z, hz⟩⟩
  have h := hl.cover.pullback t
  obtain ⟨B, a, hc, ⟨e⟩, _, hm'⟩ := exists_moving_divisor_in_chart (q := t ≫ q)
    h.frames h.generated (𝟙 T) hd (t ⁻¹ᵁ V) z hz
  have hb : topologicalKrullDim B ≤ 0 := by
    simpa using cartier_dimension_drop a (h.frames.ideal_equations e) (n := 0) (by simpa using hd)
  let C : SurfacePointCut q :=
    ⟨B, a ≫ t, inferInstance, actualProperZeroDimensional_isFinite _ hb⟩
  have hr : Set.range C.i ⊆ (V : Set W) := by
    rintro _ ⟨y, rfl⟩
    exact hm' ⟨⟨a y, rfl⟩, ⟨y, rfl⟩⟩
  have ho := grid_terminal ha hl hm C hv hr
  filter_upwards [grid_left ha hl hm hw ho e x (y + 1)] with n hn
  rw [← hn, ← diff_stepY]
  have hq := finite_step_zero (lineDual A) hl.cover.frames hm.cover.frames C n
  change stepY (flagRanks q (lineDual A) L M (a ≫ t) n) = 0 at hq
  rw [hq, diff_zero]

end GradedSections
end WP.NefFoundations
