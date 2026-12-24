import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathMetric

/-! Recover positive germs at each label from a single ordinary orientation test. -/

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


variable {n : ℕ} (P : PeripheralSystem R.val n)

theorem positive_signed {x : CompleteSurface R.val} (hx : PositiveGerm E x)
    (hE : ∀ i, SignedGerm E (referenceCentre P i)) :
    ∀ i, PositiveGerm E (referenceCentre P i) := by
  let p := E ∘ referenceProjection R
  have hp : IsLocalHomeomorph p := E.isLocalHomeomorph.comp (projection_local R)
  obtain ⟨_, F, _, _, hg⟩ :=
    realize R p hp (fun a z => congrArg E (projection_deck a z))
  let U := {y | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E y}
  have h (z : ℍ) (hz : referenceProjection R z ∈ U) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z :=
    hg id z continuousAt_id (hz.comp z (reference_analytic R z))
  have ho := dense_orientation F (Homeomorph.refl ℍ) (show U ∈ 𝓝 x from hx) h
  intro i
  exact (hE i).resolve_right fun h' => vertical_exclusion F ho (reflected_orientation h' F hg)


omit [IsManifold 𝓘(ℂ) ∞ M] in
theorem positive_reference {x : CompleteSurface R.val} (hx : PositiveGerm E x) :
    ∃ z, PositiveGerm E (referenceProjection R z) := by
  let U := {u | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E u}
  obtain ⟨_,hv,⟨q,rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint (linearGroup R.val) x) (_root_.interior U) (interior_mem_nhds.mpr hx)
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (linearGroup R.val) q
  exact ⟨z,mem_interior_iff_mem_nhds.mp hv⟩

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
