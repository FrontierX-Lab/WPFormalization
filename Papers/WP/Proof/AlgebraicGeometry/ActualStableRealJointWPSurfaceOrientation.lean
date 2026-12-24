import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceReverse

/-! Detect the direction of a developing map at any ordinary or added point. -/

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

variable {M : Type} [TopologicalSpace M]

variable [ChartedSpace ℂ M]
variable [IsManifold 𝓘(ℂ) ∞ M]

open Mirror
variable {R : CofiniteSurfaceGroup} {E : CompleteSurface R.val ≃ₜ M}

theorem dense_orientation (F g : ℍ ≃ₜ ℍ) {x : CompleteSurface R.val}
    {U : Set (CompleteSurface R.val)} (hU : U ∈ 𝓝 x)
    (h : ∀ z, referenceProjection R (g z) ∈ U → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z) :
    IsotopicToIdentity F := by
  obtain ⟨_, hv, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint (linearGroup R.val) x) (_root_.interior U) (interior_mem_nhds.mpr hU)
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (linearGroup R.val) q
  obtain ⟨w, rfl⟩ := g.surjective z
  have hv' : referenceProjection R (g w) ∈ _root_.interior U := hv
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F w := by
    apply removable_at w F F.continuous.continuousAt
    have hc : ContinuousAt (referenceProjection R ∘ g) w :=
      (reference_analytic R (g w)).continuousAt.comp g.continuous.continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hc (isOpen_interior.mem_nhds hv'))] with u hu
    exact h u (interior_subset hu)
  exact oriented F w (ha.of_le (by simp)) ((regular_symm F w ha).of_le (by simp))

theorem reflected_orientation {x : CompleteSurface R.val}
    (h : ∀ᶠ z in 𝓝 x, E z = (centered (E x)).symm (conj (centered x z)))
    (F : ℍ ≃ₜ ℍ)
    (hg : ∀ (g : ℍ → ℍ) z, ContinuousAt g z →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ g) z →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (F ∘ g) z) :
    IsotopicToIdentity (vertical.trans F) := by
  let c := centered x
  let d := centered (E x)
  let U := {y | y ∈ c.source ∧ conj (c y) ∈ d.target ∧
    ∀ᶠ z in 𝓝 y, E z = d.symm (conj (c z))}
  have hU : U ∈ 𝓝 x := by
    have ht : Tendsto (conj ∘ c) (𝓝 x) (𝓝 0) := by
      simpa only [Function.comp_apply, c, center_zero, map_zero] using
        (Complex.continuous_conj.continuousAt.comp
          (c.continuousAt (center_source x))).tendsto
    filter_upwards [c.open_source.eventually_mem (center_source _),
      ht.eventually (d.open_target.eventually_mem (center_target _)),
      eventually_eventually_nhds.mpr h] with z hz ha hb
    exact ⟨hz, ha, hb⟩
  refine dense_orientation _ vertical hU (fun z hz => ?_)
  apply hg _ _ vertical.continuous.continuousAt
  have ha := (reference_analytic R (vertical z)).continuousAt
  have hs : ∀ᶠ w in 𝓝 (vertical z),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (c ∘ referenceProjection R) w := by
    filter_upwards [ha.eventually (c.open_source.eventually_mem hz.1)] with w hw
    exact (center_smooth x hw).comp w (reference_analytic R w)
  apply ((center_inverse_smooth (E x) hz.2.1).comp z
    (reverse_smooth _ hs)).congr_of_eventuallyEq
  exact (ha.comp vertical.continuous.continuousAt).eventually hz.2.2

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
