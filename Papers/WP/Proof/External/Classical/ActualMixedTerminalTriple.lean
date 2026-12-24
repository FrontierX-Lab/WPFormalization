import Papers.WP.Proof.External.Classical.ActualTerminalDifferenceDegrees

/-! Construct three actual successive intersections using independently
moved terminal divisors. The second self-intersection also lies on a
generating chart for the surface pencil used for interpolation. -/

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


variable [IsClosedImmersion t] [IsIntegral T] [IsClosedImmersion i] [IsIntegral R]
    {j : S ⟶ T} [IsClosedImmersion j] [IsIntegral S]
    {a b : ℕ} {r s z : ℝ}

include ha hl hm hw

set_option maxHeartbeats 900000 in
-- The three different terminal points lie on two different curves.
theorem terminal_triple (hi : topologicalKrullDim R ≤ 1) (hj : topologicalKrullDim S ≤ 1)
    (di : (Scheme.Modules.pullback t).obj L ≅ ideal i)
    (dj : (Scheme.Modules.pullback t).obj M ≅ ideal j)
    (fi : RecordsDifferences q A L M (i ≫ t) (a + 1) b)
    (fj : RecordsDifferences q A L M (j ≫ t) a (b + 1))
    (hr : ∀ᶠ n : ℕ in atTop, diff (ranks q (lineDual A) L M n) (a + 1 + 1) b = r)
    (hs : ∀ᶠ n : ℕ in atTop, diff (ranks q (lineDual A) L M n) (a + 1) (b + 1) = s)
    (hz : ∀ᶠ n : ℕ in atTop, diff (ranks q (lineDual A) L M n) a (b + 1 + 1) = z) :
    ∃ X Y Z : SurfacePointCut (t ≫ q),
      (actualProperCycleDegree (t ≫ q) X.cycle : ℝ) = r ∧
      (actualProperCycleDegree (t ≫ q) Y.cycle : ℝ) = s ∧
      (actualProperCycleDegree (t ≫ q) Z.cycle : ℝ) = z ∧
      InterpolatingCartierSlice X Y Z := by
  have hL := hl.cover.pullback t
  have hM := hm.cover.pullback t
  obtain ⟨O, F, ho, hv, ⟨d₁⟩⟩ := hL.frames.inverse_coordinates
  obtain ⟨P, G, hp, hw', ⟨d₂⟩⟩ := hM.frames.inverse_coordinates
  obtain ⟨X, xx, _, hx⟩ := move_terminal (t := t) (i := i) ha hl hm hL d₁ hi ⊤ trivial
  obtain ⟨Y, xy, _, hy⟩ := move_terminal (t := t) (i := i) ha hl hm hM d₂ hi ⊤ trivial
  obtain ⟨V, hV, hg⟩ := hm (t (j (genericPoint S)))
  obtain ⟨Z, yy, hZ, hu⟩ := move_terminal (t := t) (i := j) ha hl hm hM d₂ hj (t ⁻¹ᵁ V) hV
  have ht := ((hg.restrict t).to_pencil d₂).interpolates P hp
    (actualFramedLinePower_overFrame _ P G 1) Z hZ
  exact ⟨X, Y, Z, fi.left_degree ha hl hm hw d₁ xx hx hr,
    fi.right_degree ha hl hm hw d₂ xy hy hs, fj.right_degree ha hl hm hw d₂ yy hu hz,
    inferInstance, _, _, _, _, O, P, F, G, R, S, i, j, ho, hp, hv, hw', inferInstance,
    inferInstance, inferInstance, inferInstance, hi, hj, ⟨d₁.symm ≪≫ di⟩, ⟨d₂.symm ≪≫ dj⟩,
    xx, xy, yy, ht⟩

end GradedSections
end WP.NefFoundations
