import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceOrientation

/-! Control all marked ends by one regular point, also for an empty marking. -/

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

theorem signed_marking {x : CompleteSurface R.val} (hx : PositiveGerm E x)
    (hE : ∀ i, SignedGerm E (referenceCentre P i)) :
    ∃ (ρ : FN.Representation R) (F : ℍ ≃ₜ ℍ),
      (∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.hom a • F z) ∧
      IsotopicToIdentity F ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm) ∧
      (∀ i, ∃ U ∈ 𝓝 (referenceCentre P i),
        ∀ z : ℍ, referenceProjection R z ∈ U → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z) := by
  let p := E ∘ referenceProjection R
  have hp : IsLocalHomeomorph p := E.isLocalHomeomorph.comp (projection_local R)
  obtain ⟨ρ, F, he, hf, hg⟩ :=
    realize R p hp (fun a z => congrArg E (projection_deck a z))
  let U := {y | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E y}
  have h (z : ℍ) (hz : referenceProjection R z ∈ U) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F z :=
    hg id z continuousAt_id (hz.comp z (reference_analytic R z))
  have ho := dense_orientation F (Homeomorph.refl ℍ) (show U ∈ 𝓝 x from hx) h
  refine ⟨ρ, F, he, ho, hf, fun i => ⟨U, ?_, h⟩⟩
  exact (hE i).resolve_right fun h' => vertical_exclusion F ho (reflected_orientation h' F hg)

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
