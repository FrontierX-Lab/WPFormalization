import Papers.WP.Proof.External.Classical.ActualAmbientIntegralFlagCut

/-! Eventual restriction in degree zero to an actual integral closed subscheme.
All finite coordinate and section lifting conditions are discharged geometrically. -/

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


variable (t : T ⟶ W) [IsClosedImmersion t] [IsIntegral T] [IsIntegral W]
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] {d : ℕ} {M : W.Modules}

theorem finite_coordinates_integral (hp : HasUnitFrames P)
    (hg : HasGeneratedCharts q (lineDual P)) (ht : topologicalKrullDim T ≤ ↑d) :
    FiniteCoordinates q hp (directUnit t) := by
  induction d generalizing T with
  | zero => exact finite_coordinates_zero hp hg.cover.generated t (by simpa using ht)
  | succ d ih =>
    by_cases hd : 1 < topologicalKrullDim T
    · obtain ⟨R, i, hi, s, e, he, hr, h⟩ := ambient_cut t hg ht
      let _ := h hd
      exact finite_coordinates_cut hp t i s e he (ih (i ≫ t) hr)
    · have ht' : topologicalKrullDim T ≤ ↑(0 + 1 : ℕ) := by simpa using le_of_not_gt hd
      obtain ⟨R, i, hi, s, e, he, hr, _⟩ := ambient_cut t hg ht'
      exact finite_coordinates_cut hp t i s e he
        (finite_coordinates_zero hp hg.cover.generated (i ≫ t) (by simpa using hr))

theorem integral_restriction_onto (hp : HasUnitFrames P)
    (hg : HasGeneratedCharts q (lineDual P)) (ht : topologicalKrullDim T ≤ ↑d) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective
      (nativeMap q ((powerStep P n).map (WP.Geometry.SectionConormal.evaluation t)) 0) := by
  obtain ⟨ι, hi, p, h⟩ := finite_coordinates_integral t hp hg ht
  exact closed_high_onto t hg hp p h

theorem integral_hilbert_difference (hg : HasGeneratedCharts q M)
    (hw : topologicalKrullDim W ≤ ↑d) :
    ∀ᶠ n : ℕ in Filter.atTop, hilbert q (lineDual M) (directUnit t) n =
      hilbert q (lineDual M) (unit W) n - hilbert q (lineDual M) (ideal t) n := by
  have ht : topologicalKrullDim T ≤ ↑d :=
    t.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans hw
  obtain ⟨ι, hi, p, h⟩ :=
    finite_coordinates_integral t hg.cover.frames.dual (generated_double_dual hg) ht
  exact closed_high_difference t hw hg p h

end GradedSections
end WP.NefFoundations
