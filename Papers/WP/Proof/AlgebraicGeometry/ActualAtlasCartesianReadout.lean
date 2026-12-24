import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasCoverComparison

/-! A Cartesian comparison on the charts and pair intersections gives
the actual comparison with the scalar extension of the finite atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves
namespace ActualAtlasCoverComparison

variable {S T X : Scheme.{0}} (s : T ⟶ S) (p : X ⟶ T)
  (U : X.OpenCover.{0}) (P : ActualAtlasSpans S U.I₀)

/-- The actual Cartesian chart and overlap squares give all the original
comparisons with the base-changed atlas. -/
def ofCartesian
    (a : ∀ i, U.X i ⟶ P.chart i)
    (ha : ∀ i, IsPullback (U.f i ≫ p) (a i) s (P.chartBase i))
    (b : ∀ i j, pullback (U.f i) (U.f j) ⟶ P.overlap i j)
    (hb : ∀ i j, IsPullback (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ p)
      (b i j) s (P.overlapBase i j))
    (hL : ∀ i j, b i j ≫ P.inclusion i j = pullback.fst (U.f i) (U.f j) ≫ a i)
    (hR : ∀ i j, b i j ≫ P.transition i j ≫ P.inclusion j i =
      pullback.snd (U.f i) (U.f j) ≫ a j) :
    ActualAtlasCoverComparison p U (P.baseChange s) where
  chartIso i := (ha i).isoPullback
  overlapIso i j := (hb i j).isoPullback
  chart_ground i := (ha i).isoPullback_hom_fst
  overlap_left i j := by
    apply pullback.hom_ext
    · change ((hb i j).isoPullback.hom ≫ (P.baseChange s).inclusion i j) ≫
        (P.baseChange s).chartBase i = _
      rw [Category.assoc, (P.baseChange s).inclusion_ground]
      change (hb i j).isoPullback.hom ≫ pullback.fst s (P.overlapBase i j) = _
      rw [(hb i j).isoPullback_hom_fst]
      rw [Category.assoc, (ha i).isoPullback_hom_fst]
    · simp only [ActualAtlasSpans.baseChange, Category.assoc, actualScalarChartMap_snd,
        (hb i j).isoPullback_hom_snd_assoc, (ha i).isoPullback_hom_snd, hL]
  overlap_right i j := by
    apply pullback.hom_ext
    · change ((hb i j).isoPullback.hom ≫ (P.baseChange s).transition i j ≫
        (P.baseChange s).inclusion j i) ≫ (P.baseChange s).chartBase j = _
      simp only [Category.assoc, (P.baseChange s).inclusion_ground,
        (P.baseChange s).transition_ground]
      change (hb i j).isoPullback.hom ≫ pullback.fst s (P.overlapBase i j) = _
      rw [(hb i j).isoPullback_hom_fst]
      rw [(ha j).isoPullback_hom_fst, pullback.condition_assoc]
    · simp only [ActualAtlasSpans.baseChange, Category.assoc, actualScalarChartMap_snd,
        actualScalarChartMap_snd_assoc, (hb i j).isoPullback_hom_snd_assoc,
        (ha j).isoPullback_hom_snd, hR]

end ActualAtlasCoverComparison
end WP.AlgebraicGeometry.MarkedCurves
