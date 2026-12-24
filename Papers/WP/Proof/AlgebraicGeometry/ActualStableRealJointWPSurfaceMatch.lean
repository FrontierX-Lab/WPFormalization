import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAdjust

/-! Move all the marks while retaining one prescribed positive complex germ. -/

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
variable [IsManifold 𝓘(ℂ) ∞ X] [IsManifold 𝓘(ℂ) ∞ M]

variable [T2Space M] [T2Space X] [ConnectedSpace M] [Infinite M] {n : ℕ}

theorem marked_signed (a : Fin n → X) (b : Fin n → M)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (E : X ≃ₜ M) {x : X} (hx : PositiveGerm E x) :
    ∃ (F : X ≃ₜ M) (y : X), PositiveGerm F y ∧
      ∀ i, F (a i) = b i ∧ SignedGerm F (a i) := by
  cases n with
  | zero => exact ⟨E, x, hx, fun i => Fin.elim0 i⟩
  | succ m =>
    let _ : Infinite X := Infinite.of_injective _ E.symm.injective
    let _ : ConnectedSpace X := E.connectedSpace_iff.mpr inferInstance
    obtain ⟨U, hu⟩ := match_germs (fun _ : Fin 1 => a 0) (fun _ => x)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    let H := U.trans E
    have hh : PositiveGerm H (a 0) := by
      have he : U (a 0) = x := (hu 0).2
      have ht : Tendsto U (𝓝 (a 0)) (𝓝 x) := he ▸ U.continuous.continuousAt.tendsto
      filter_upwards [ht.eventually hx, (hu 0).1.1] with z hz hz'
      exact hz.comp z hz'
    obtain ⟨V, hv⟩ := match_germs (H ∘ a) b (H.injective.comp ha) hb
    have hh' : PositiveGerm (H.trans V) (a 0) := by
      filter_upwards [hh, H.continuous.continuousAt.eventually (hv 0).1.1] with z hz hv'
      exact hv'.comp z hz
    obtain ⟨F, hf, he, hs⟩ := signed_family a ha (H.trans V) hh' Finset.univ
    exact ⟨F, a 0, hf, fun i => ⟨(he i).trans (hv i).2, hs _ (Finset.mem_univ _)⟩⟩

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
