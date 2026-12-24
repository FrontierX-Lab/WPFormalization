import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasPartitionStokes

/-! The terms in the chartwise Stokes argument agree on the sheets of an
common open refinement when the scalar weights agree along the chart arrows. -/

noncomputable section
set_option autoImplicit false

open Filter Function ContinuousAlternatingMap
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : OpenSmoothChartArrows ι A E) {n : ℕ}

/-- The differentiated cutoff of a compatible form transforms by the same
chart pullback, provided the scalar cutoff agrees along that arrow. -/
theorem cutoffDerivative_compatible (α : C.forms n) (a : A)
    {χ ψ : E → ℝ} {x : E} (hx : x ∈ C.overlap a)
    (hψ : DifferentiableAt ℝ ψ (C.arrow a x))
    (hWeight : ∀ y ∈ C.overlap a, χ y = ψ (C.arrow a y)) :
    realExteriorCutoffDerivative χ (α.val (C.source a)) x =
      (realExteriorCutoffDerivative ψ (α.val (C.target a)) (C.arrow a x)).compContinuousLinearMap
        (fderiv ℝ (C.arrow a) x) := by
  have hGerm : χ =ᶠ[𝓝 x] ψ ∘ C.arrow a := by
    filter_upwards [(C.overlapOpen a).mem_nhds hx] with y hy
    exact hWeight y hy
  have hSmooth := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
  have hArrow := hSmooth.differentiableAt (by simp)
  calc
    _ = realExteriorCutoffDerivative (ψ ∘ C.arrow a)
        (fun y => (α.val (C.target a) (C.arrow a y)).compContinuousLinearMap
          (fderiv ℝ (C.arrow a) y)) x := by
      simp only [realExteriorCutoffDerivative, hGerm.fderiv_eq (𝕜 := ℝ), C.compatible α a hx]
    _ = _ := realExteriorCutoffDerivative_pullback (α.val (C.target a)) hArrow hψ

end WP.Geometry.Cohomology.OpenSmoothChartArrows

namespace WP.Geometry.Cohomology

variable {ι A : Type} {n : ℕ} {G H K : Type} [Fintype G] [Fintype H] [Fintype K]
  {C : OpenSmoothChartArrows ι A (RealChartPoint (n + 1))}

/-- Two actual sheets that differ by a chart arrow have equal pulled-back
Stokes terms if both their differentiated and undifferentiated weights agree. -/
theorem overlapLift_cutoffDerivative_agree {W : Set (RealChartPoint (n + 1))} (hW : IsOpen W)
    (a : A) {i j : ι} (hSource : C.source a = i) (hTarget : C.target a = j)
    (L : FiniteQuotientOverlapLift G K W (C.chart i))
    (R : FiniteQuotientOverlapLift H K W (C.chart j))
    (s : L.Sheet) (t : R.Sheet)
    (hOverlap : ∀ x ∈ W, L.map s x ∈ C.overlap a)
    (hMap : ∀ x ∈ W, C.arrow a (L.map s x) = R.map t x)
    (α : C.forms n) {χ ψ η ξ : RealChartPoint (n + 1) → ℝ}
    (hWeight : ∀ y ∈ C.overlap a, χ y = ψ (C.arrow a y))
    (hValue : ∀ y ∈ C.overlap a, η y = ξ (C.arrow a y))
    (hDifferentiable : ∀ y ∈ C.chart j, DifferentiableAt ℝ ψ y)
    {x : RealChartPoint (n + 1)} (hx : x ∈ W) :
    (realChartWeight η (realExteriorCutoffDerivative χ (α.val i))
      (L.map s x)).compContinuousLinearMap (L.differential s x) =
    (realChartWeight ξ (realExteriorCutoffDerivative ψ (α.val j))
      (R.map t x)).compContinuousLinearMap (R.differential t x) := by
  subst i
  subst j
  have hy := hOverlap x hx
  have hSmooth := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hy)
  have hArrow := hSmooth.differentiableAt (by simp)
  have hL := (L.hasDerivative s x hx).hasFDerivAt (hW.mem_nhds hx)
  have hR := (R.hasDerivative t x hx).hasFDerivAt (hW.mem_nhds hx)
  have hGerm : C.arrow a ∘ L.map s =ᶠ[𝓝 x] R.map t := by
    filter_upwards [hW.mem_nhds hx] with y hy'
    exact hMap y hy'
  have hDerivative := hGerm.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hArrow hL.differentiableAt, hL.fderiv, hR.fderiv] at hDerivative
  simp only [realChartWeight]
  rw [C.cutoffDerivative_compatible α a hy (hDifferentiable _ (C.mapsTo a hy)) hWeight,
    hValue _ hy, hMap x hx]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply]
  exact congrArg (fun D : RealChartPoint (n + 1) →L[ℝ] RealChartPoint (n + 1) =>
    ξ (R.map t x) • realExteriorCutoffDerivative ψ (α.val (C.target a)) (R.map t x) (D ∘ v))
    hDerivative

end WP.Geometry.Cohomology
