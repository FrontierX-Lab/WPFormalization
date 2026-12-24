import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! The scheme-theoretic graph closure of a map on a dense open supplies
a proper surjective modification over the whole original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X P S : Scheme.{0}} (g : X ⟶ S) (p : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : U.ι ≫ g = a ≫ p)

private abbrev graph := pullback.lift U.ι a ha

/-- The actual closed scheme-theoretic graph over the whole scheme. -/
abbrev actualDenseChartGraphClosure : Scheme.{0} := (graph g p U a ha).image

/-- Projection of the graph closure to the original scheme. -/
def actualDenseChartGraphClosure_projection :
    actualDenseChartGraphClosure g p U a ha ⟶ X :=
  (graph g p U a ha).imageι ≫ pullback.fst g p

/-- Projection of the graph closure to its proper ambient scheme. -/
def actualDenseChartGraphClosure_ambient :
    actualDenseChartGraphClosure g p U a ha ⟶ P :=
  (graph g p U a ha).imageι ≫ pullback.snd g p

/-- The map from the original dense chart into its actual graph closure. -/
def actualDenseChartGraphClosure_chart : U.toScheme ⟶ actualDenseChartGraphClosure g p U a ha :=
  (graph g p U a ha).toImage

@[reassoc (attr := simp)]
theorem actualDenseChartGraphClosure_chart_projection :
    actualDenseChartGraphClosure_chart g p U a ha ≫
      actualDenseChartGraphClosure_projection g p U a ha = U.ι := by
  simp [actualDenseChartGraphClosure_chart, actualDenseChartGraphClosure_projection]

@[reassoc (attr := simp)]
theorem actualDenseChartGraphClosure_chart_ambient :
    actualDenseChartGraphClosure_chart g p U a ha ≫
      actualDenseChartGraphClosure_ambient g p U a ha = a := by
  simp [actualDenseChartGraphClosure_chart, actualDenseChartGraphClosure_ambient]

theorem actualDenseChartGraphClosure_ground :
    actualDenseChartGraphClosure_projection g p U a ha ≫ g =
      actualDenseChartGraphClosure_ambient g p U a ha ≫ p := by
  simp only [actualDenseChartGraphClosure_projection, actualDenseChartGraphClosure_ambient,
    Category.assoc, pullback.condition]

instance [IsProper p] : IsProper (actualDenseChartGraphClosure_projection g p U a ha) := by
  unfold actualDenseChartGraphClosure_projection
  infer_instance

/-- Properness and surjectivity of the projection are actual scheme
properties of the graph closure. -/
theorem actualDenseChartGraphClosure_projection_surjective [IsProper p]
    (hU : Dense (U : Set X)) : Surjective (actualDenseChartGraphClosure_projection g p U a ha) := by
  let f := actualDenseChartGraphClosure_projection g p U a ha
  let b := actualDenseChartGraphClosure_chart g p U a ha
  have hf : IsClosed (Set.range f) := by
    rw [← Set.image_univ]
    exact f.isClosedMap _ isClosed_univ
  have H : (U : Set X) ⊆ Set.range f := by
    rw [← Scheme.Opens.range_ι, ← actualDenseChartGraphClosure_chart_projection g p U a ha]
    rintro _ ⟨x, rfl⟩
    exact ⟨b x, rfl⟩
  have hRange : Set.range f = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← hU.closure_eq]
    exact hf.closure_subset_iff.mpr H
  exact ⟨Set.range_eq_univ.mp hRange⟩

end WP.AlgebraicGeometry.MarkedCurves
