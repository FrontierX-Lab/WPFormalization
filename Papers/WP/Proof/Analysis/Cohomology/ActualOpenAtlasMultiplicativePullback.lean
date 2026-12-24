import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasWedge
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasSmoothMap

/-! Smooth maps preserve the actual exterior multiplication and its constant
unit on the chart cochain complexes. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B : Type} {d e : ℕ}
  {C : OpenSmoothChartArrows I A (Fin d → ℝ)}
  {D : OpenSmoothChartArrows J B (Fin e → ℝ)} (P : OpenSmoothChartMap C D)

/-- Pullback of an actual shuffle wedge is the wedge of the two pullbacks. -/
theorem pullbackForm_wedge {p q : ℕ} (α : D.forms p) (β : D.forms q) :
    P.pullbackForm (D.wedge α β) = C.wedge (P.pullbackForm α) (P.pullbackForm β) := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · rw [P.pullbackForm_apply _ i hx, D.wedge_apply, C.wedge_apply,
      P.pullbackForm_apply α i hx, P.pullbackForm_apply β i hx]
    exact (actualRealContinuousWedge_compContinuousLinearMap
      (fderiv ℝ (P.onChart i) x) (α.val (P.onIndex i) (P.onChart i x))
      (β.val (P.onIndex i) (P.onChart i x))).symm
  · rw [(P.pullbackForm (D.wedge α β)).property.2.1 i x hx,
      (C.wedge (P.pullbackForm α) (P.pullbackForm β)).property.2.1 i x hx]

/-- The real constant unit is natural for every smooth atlas map. -/
theorem pullbackForm_wedgeUnit : P.pullbackForm D.wedgeUnit = C.wedgeUnit := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · rw [P.pullbackForm_apply _ i hx, D.wedgeUnit_apply _ (P.mapsChart i hx),
      C.wedgeUnit_apply i hx]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · rw [(P.pullbackForm D.wedgeUnit).property.2.1 i x hx, C.wedgeUnit.property.2.1 i x hx]

end WP.Geometry.Cohomology.OpenSmoothChartMap
