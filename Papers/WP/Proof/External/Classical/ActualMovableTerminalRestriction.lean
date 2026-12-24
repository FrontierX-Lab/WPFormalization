import Papers.WP.Proof.External.Classical.ActualDifferenceIntegralSurface

/-! Move a terminal intersection into the requested chart and a chart
of the ambient positive twist simultaneously. -/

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


variable [IsClosedImmersion t] [IsClosedImmersion i] [IsIntegral R]

omit [IsIntegral W] [CharZero K] [IsAlgClosed K] [Uncountable K] in
theorem RecordsDifferences.degree {a b : ℕ} (X : SurfacePointCut (t ≫ q))
    (h : RecordsDifferences q A L M (X.i ≫ t) a b) (hp : HasUnitFrames (lineDual A)) :
    ∀ᶠ n : ℕ in atTop, (actualProperCycleDegree (t ≫ q) X.cycle : ℝ) =
      diff (ranks q (lineDual A) L M n) a b := by
  let _ := X.closed
  let _ : IsFinite ((X.i ≫ t) ≫ q) := by rw [Category.assoc]; exact X.finite
  filter_upwards [h 0 0] with n hn
  rw [Nat.add_zero, Nat.add_zero] at hn
  have hh := (hilbert_point q hp (X.i ≫ t) n).symm.trans hn
  rw [Category.assoc] at hh
  rw [X.degree_eq, Int.cast_natCast]
  exact hh

include ha hl hm in
theorem move_terminal [IsIntegral T] {D B : T.Modules} (hD : HasSectionCover B)
    (u : B ≅ lineDual D) (hi : topologicalKrullDim R ≤ 1)
    (V : T.Opens) (hv : i (genericPoint R) ∈ V) :
    ∃ X : SurfacePointCut (t ≫ q), CartierPoint i D X ∧ Set.range X.i ⊆ (V : Set T) ∧
      GridOnto q (lineDual A) L M (X.i ≫ t) := by
  let x := genericPoint R
  obtain ⟨U, hu, hg⟩ := ha (t (i x))
  let _ : Nonempty U := ⟨⟨_, hu⟩⟩
  obtain ⟨S, s, hs, ⟨e⟩, h₁, h₂⟩ := exists_moving_divisor_in_chart (q := t ≫ q)
    hD.frames hD.generated i hi (V ⊓ t ⁻¹ᵁ U) x ⟨hv, hu⟩
  let X := curveIntersectionCut (t ≫ q) hi h₁
  have hX : Set.range X.i ⊆ (↑(V ⊓ t ⁻¹ᵁ U : T.Opens) : Set T) :=
    (curveIntersectionCut_support hi h₁).trans h₂
  let _ := X.closed
  let C : SurfacePointCut q :=
    ⟨X.terminal, X.i ≫ t, inferInstance, by rw [Category.assoc]; exact X.finite⟩
  refine ⟨X, curveIntersectionCut_cartier hi h₁ hD.frames u e,
    fun _ hz => (hX hz).1, grid_terminal ha hl hm C hg ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (hX ⟨y, rfl⟩).2

end GradedSections
end WP.NefFoundations
