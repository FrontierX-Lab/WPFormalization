import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingFilling
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceMarking
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceInitial

/-! Uniformization with prescribed cusp labels in the actual topological genus. -/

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


variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {g : ℕ}


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource

theorem model_uniformization (D : ReferencePants R P g) (h : 2 < 2 * g + n)
    (V : M ≃ₜ WP.Topology.StandardOrientable.model g 0) (b : Fin n → M)
    (hb : Function.Injective b) :
    ∃ (r : MarkedRepresentation P 0) (K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage r)),
      ∀ i, K (b i) = markedCentre r i := by
  obtain ⟨E, x, hx, hE⟩ := model_marking P D h V b hb
  obtain ⟨ρ, F, he, ho, hf, hu⟩ := signed_marking P hx (fun i => (hE i).2)
  have hc := marked_ends P F hu
  let r : MarkedRepresentation P 0 :=
    ⟨ρ, (actual_zero_mixedAdmissible_iff P ρ).mpr (admissible P ρ F he ho hc)⟩
  obtain ⟨K, hK⟩ := analytic_filling r E F he hc hf
  refine ⟨r, K, fun i => ?_⟩
  rw [← (hE i).1, hK]

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
