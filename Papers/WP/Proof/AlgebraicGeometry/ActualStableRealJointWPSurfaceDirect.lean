import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceReflection

/-! Orient a topological marking by straightening a single complex germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.CompleteFiniteType
open Surface.Capping

open WP.Topology.RelativeHomeomorphGerm WP.Topology.PlanarDiskCollarGerm
open WP.Topology.CanonicalOrientableBoundary LeanEval.Topology.ClassificationOfSurfaces
open scoped ComplexConjugate unitInterval

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

variable [ChartedSpace ℂ X] [ChartedSpace ℂ M]
variable [IsManifold 𝓘(ℂ) ∞ X] [IsManifold 𝓘(ℂ) ∞ M]

variable [T2Space M]

theorem direct_chart {g : ℕ} (hg : 0 < g)
    (U : X ≃ₜ WP.Topology.StandardOrientable.model g 0) (E : X ≃ₜ M) :
    ∃ (H : X ≃ₜ M) (x : X), ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H z := by
  obtain ⟨p, J, a, hp, hJ⟩ := reflected_chart hg U
  let x := p 0
  let l := (centered x).trans (centered (E x)).symm
  have hl : x ∈ l.source := ⟨center_source x, by
    change centered x x ∈ (centered (E x)).target
    rw [center_zero]
    exact center_target _⟩
  have he : l x = E x := by
    change (centered (E x)).symm (centered x x) = _
    rw [center_zero, center_inverse]
  have ha : l x ∈ (centered (E x)).source := he.symm ▸ center_source (E x)
  have hz : centered (E x) (l x) = 0 := by rw [he, center_zero]
  obtain ⟨H, _, _, _, hH⟩ := exists_compact_change_matching_local_chart p E (J.trans E)
    l (centered (E x)) a hp hl ha hz he.symm (hJ.mono fun _ h => congrArg E h)
  have hi : Tendsto p.symm (𝓝 x) (𝓝 0) := by
    simpa only [x, p.left_inv hp] using (p.symm.continuousAt (p.map_source hp)).tendsto
  have hf : H =ᶠ[𝓝 x] l := by
    filter_upwards [hi.eventually hH, p.open_target.eventually_mem (p.map_source hp)]
      with y hy ht
    rwa [p.right_inv ht] at hy
  refine ⟨H, x, ?_⟩
  filter_upwards [l.open_source.eventually_mem hl, eventually_eventually_nhds.mpr hf] with z hm hh
  exact ((center_inverse_smooth (E x) hm.2).comp z
    (center_smooth x hm.1)).congr_of_eventuallyEq hh

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
