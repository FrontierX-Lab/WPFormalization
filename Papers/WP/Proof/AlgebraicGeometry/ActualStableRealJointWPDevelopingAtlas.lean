import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRemovable

/-! The complex atlas on a topological covering pulled back from the base. -/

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

def pulled (x : X) : OpenPartialHomeomorph X ℂ :=
  (h.localInverseAt x).symm.trans (chartAt ℂ (p x))

theorem pulled_apply (x y : X) : pulled h x y = chartAt ℂ (p x) (p y) := by
  change chartAt ℂ (p x) ((h.localInverseAt x).symm y) = _
  rw [h.localInverseAt_symm]

@[instance_reducible] def pullAtlas : ChartedSpace ℂ X where
  atlas := range (pulled h)
  chartAt := pulled h
  mem_chart_source x := by
    refine ⟨h.self_mem_localInverseAt_target, ?_⟩
    change (h.localInverseAt x).symm x ∈ (chartAt ℂ (p x)).source
    rw [h.localInverseAt_symm]
    exact mem_chart_source ℂ (p x)
  chart_mem_atlas x := ⟨x, rfl⟩

theorem pulled_back (x : X) {z : ℂ} (hz : z ∈ (pulled h x).target) :
    p ((pulled h x).symm z) = (chartAt ℂ (p x)).symm z :=
  h.apply_localInverseAt_of_mem hz.2

variable [IsManifold 𝓘(ℂ) ∞ M]

theorem pullManifold : letI := pullAtlas h; IsManifold 𝓘(ℂ) ∞ X := by
  let _ := pullAtlas h
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := he'
  intro z hz
  have hx : z ∈ (pulled h x).target := hz.1.1
  have hy : (pulled h x).symm z ∈ (pulled h y).source := hz.1.2
  have hy' : (chartAt ℂ (p x)).symm z ∈ (chartAt ℂ (p y)).source := by
    have hh : (h.localInverseAt y).symm ((pulled h x).symm z) ∈
        (chartAt ℂ (p y)).source := hy.2
    rwa [h.localInverseAt_symm, pulled_back h x hx] at hh
  have ha := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas (p x)) hx.1
  have hb := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
    (chart_mem_maximalAtlas (p y)) hy'
  apply ContDiffAt.contDiffWithinAt
  apply (hb.comp z ha).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(pulled h x).open_target.eventually_mem hx] with w hw
  change pulled h y ((pulled h x).symm w) = chartAt ℂ (p y) ((chartAt ℂ (p x)).symm w)
  rw [pulled_apply, pulled_back h x hw]

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
