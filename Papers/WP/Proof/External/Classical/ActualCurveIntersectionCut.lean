import Papers.WP.Proof.External.Classical.ActualCartierRestrictionToIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualCurveDimensionCharts

/-! Noncontainment gives a finite schematic intersection on a proper integral curve. -/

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


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {Y Z : Scheme.{0}} [IsIntegral Y] {a : Y ⟶ W} {v : Z ⟶ W}
    [IsClosedImmersion a] [IsClosedImmersion v] [IsProper q]

attribute [local instance] specializationOrder

omit [IsClosedImmersion a] in
/-- Two comparable intersection points would specialize the generic point twice. -/
theorem curve_pullback_zero_dimensional (da : topologicalKrullDim Y ≤ 1)
    (h : ¬ Set.range a ⊆ Set.range v) : topologicalKrullDim ↥(pullback a v : Scheme.{0}) ≤ 0 := by
  let f := pullback.fst a v
  have hn : genericPoint ↥Y ∉ Set.range f := by
    intro hg
    apply pullback_range_proper a v h
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoint_closure ↥Y]
    exact closure_minimal (Set.singleton_subset_iff.mpr hg) f.isClosedEmbedding.isClosed_range
  rw [sober_dimension_eq_order, Order.krullDim_nonpos_iff_forall_isMax]
  intro x y hxy
  have hs := (actualScheme_dimensionLeOne_iff_specializations Y).mp da (f x) (f y)
    (genericPoint ↥Y) (hxy.map f.continuous) (genericPoint_specializes _)
  exact (f.isClosedEmbedding.injective (hs.resolve_right fun e => hn ⟨y, e⟩)).symm.le

/-- Use the fiber product itself. No reduction or separability assumption is made. -/
def curveIntersectionCut (q : W ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (da : topologicalKrullDim Y ≤ 1) (h : ¬ Set.range a ⊆ Set.range v) :
    SurfacePointCut q where
  terminal := pullback a v
  i := pullback.fst a v ≫ a
  closed := inferInstance
  finite := actualProperZeroDimensional_isFinite _ (curve_pullback_zero_dimensional da h)

/-- Containing the support intersection in the chart suffices for interpolation. -/
theorem curveIntersectionCut_support (da : topologicalKrullDim Y ≤ 1)
    (h : ¬ Set.range a ⊆ Set.range v) :
    Set.range (curveIntersectionCut q da h).i ⊆ Set.range a ∩ Set.range v := by
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨pullback.fst a v z, rfl⟩, ⟨pullback.snd a v z, by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition]
    rfl⟩⟩

end WP.NefFoundations
