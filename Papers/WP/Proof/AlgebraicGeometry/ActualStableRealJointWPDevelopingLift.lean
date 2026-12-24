import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingAtlas

/-! A continuous lift to the pulled-back atlas is analytic exactly over an analytic map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace ℂ M] {p : X → M} (h : IsLocalHomeomorph p)

variable [IsManifold 𝓘(ℂ) ∞ M]

theorem analytic_projection : letI := pullAtlas h; ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ p := by
  let _ := pullAtlas h
  let _ := pullManifold h
  intro x
  have ha := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
  have hb := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas (p x)) (mem_chart_target ℂ (p x))
  apply (hb.comp_of_eq ha (pulled_apply h x x)).congr_of_eventuallyEq
  filter_upwards [h.continuous.continuousAt.eventually
    ((chartAt ℂ (p x)).open_source.eventually_mem (mem_chart_source ℂ (p x)))] with z hz
  change p z = (chartAt ℂ (p x)).symm (pulled h x z)
  rw [pulled_apply, (chartAt ℂ (p x)).left_inv hz]

theorem analytic_lift {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {f : Z → X} {x : Z} (hc : ContinuousAt f x)
    (ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (p ∘ f) x) :
    letI := pullAtlas h; ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x := by
  let _ := pullAtlas h
  let _ := pullManifold h
  have hc' := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas (p (f x))) (mem_chart_source ℂ (p (f x)))
  have hb := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas (f x)) (mem_chart_target ℂ (f x))
  apply (hb.comp_of_eq (hc'.comp x ha) (pulled_apply h (f x) (f x)).symm).congr_of_eventuallyEq
  filter_upwards [hc.eventually
    ((pulled h (f x)).open_source.eventually_mem (mem_chart_source ℂ (f x)))] with z hz
  change f z = (pulled h (f x)).symm (chartAt ℂ (p (f x)) (p (f z)))
  rw [← pulled_apply h, (pulled h (f x)).left_inv hz]

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
