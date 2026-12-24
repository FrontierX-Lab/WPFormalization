import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceDirect

/-! Regular or reflected charts can be arranged locally at all the marked points. -/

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
open scoped ComplexConjugate

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

variable [ChartedSpace ℂ X] [ChartedSpace ℂ M]

def PositiveGerm (E : X ≃ₜ M) (x : X) : Prop :=
  ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E z

def SignedGerm (E : X ≃ₜ M) (x : X) : Prop :=
  PositiveGerm E x ∨
    ∀ᶠ z in 𝓝 x, E z = (centered (E x)).symm (conj (centered x z))

theorem PositiveGerm.transfer {E F : X ≃ₜ M} {x : X} (h : PositiveGerm E x)
    (he : F =ᶠ[𝓝 x] E) : PositiveGerm F x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with z hz hf
  exact hz.congr_of_eventuallyEq hf

theorem SignedGerm.transfer {E F : X ≃ₜ M} {x : X} (h : SignedGerm E x)
    (he : F =ᶠ[𝓝 x] E) : SignedGerm F x := by
  rcases h with h | h
  · exact Or.inl (h.transfer he)
  right
  filter_upwards [h, he] with z hz hf
  rw [he.eq_of_nhds, hf, hz]

variable [IsManifold 𝓘(ℂ) ∞ X] [IsManifold 𝓘(ℂ) ∞ M]

theorem signed_germ {E : X ≃ₜ M} {x : X} {y : M} {s : ℤ}
    (h : ∀ᶠ z in 𝓝 x, E z = (centered y).symm (signMap s 0 (centered x z))) :
    E x = y ∧ SignedGerm E x := by
  by_cases hs : s = 1
  · have he : ∀ᶠ z in 𝓝 x, E z = (centered y).symm (centered x z) := by
      simpa [signMap, hs] using h
    refine ⟨by simpa using he.self_of_nhds, Or.inl ?_⟩
    have ht : Tendsto (centered x) (𝓝 x) (𝓝 0) := by
      simpa only [center_zero] using ((centered x).continuousAt (center_source x)).tendsto
    filter_upwards [eventually_eventually_nhds.mpr he,
      (centered x).open_source.eventually_mem (center_source x),
      ht.eventually ((centered y).open_target.eventually_mem (center_target y))] with z hz ha hb
    exact ((center_inverse_smooth y hb).comp z (center_smooth x ha)).congr_of_eventuallyEq hz
  have hs' (z : ℂ) : signMap s 0 z = conj z := by
    rw [signMap, ite_eq_right hs]
    change (AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) : ℂ) * conj z = _
    simp
  have he : ∀ᶠ z in 𝓝 x, E z = (centered y).symm (conj (centered x z)) := by
    simpa only [hs'] using h
  have hy : E x = y := by simpa using he.self_of_nhds
  exact ⟨hy, Or.inr (by rw [hy]; exact he)⟩

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
