import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceMatch

/-! Choose a marking positive in at least one ordinary complex chart. -/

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

omit [ConnectedSpace M] in
theorem initial_germ (D : ReferencePants R P g) (h : 2 < 2 * g + n)
    (V : M ≃ₜ WP.Topology.StandardOrientable.model g 0) :
    ∃ (H : CompleteSurface R.val ≃ₜ M) (x : CompleteSurface R.val), PositiveGerm H x := by
  obtain ⟨U⟩ := reference_model P D
  let F := U.trans V.symm
  by_cases hg : 0 < g
  · exact direct_chart hg U F
  have h₀ : g = 0 := by omega
  subst g
  let _ := reference_compact R
  let i : Fin n := ⟨0, by omega⟩
  let x := referenceCentre P i
  let J : punctured x ≃ₜ punctured (F x) := F.subtype (fun y => by
    change y ≠ x ↔ F y ≠ F x
    exact (not_congr F.injective.eq_iff).symm)
  obtain ⟨e⟩ := reference_plane P D i
  obtain ⟨a⟩ := punctured_uniformization x ⟨e⟩
  obtain ⟨b⟩ := punctured_uniformization (F x) ⟨J.symm.trans e⟩
  obtain ⟨T, _, _⟩ := puncture_extension x (F x) (a.trans b.symm)
  exact ⟨T.toHomeomorph, x, Eventually.of_forall fun y => (T.contMDiff y).of_le (by simp)⟩

theorem model_marking (D : ReferencePants R P g) (h : 2 < 2 * g + n)
    (V : M ≃ₜ WP.Topology.StandardOrientable.model g 0) (b : Fin n → M)
    (hb : Function.Injective b) :
    ∃ (F : CompleteSurface R.val ≃ₜ M) (y : CompleteSurface R.val), PositiveGerm F y ∧
      ∀ i, F (referenceCentre P i) = b i ∧ SignedGerm F (referenceCentre P i) := by
  obtain ⟨F, x, hx⟩ := initial_germ P D h V
  obtain ⟨_, _, _, e, _⟩ := disk_patch (F x)
  let _ : Infinite M := Infinite.of_injective (fun z : ℂ => (e.symm z).val)
    (Subtype.val_injective.comp e.symm.injective)
  exact marked_signed _ b (referenceCentre_injective P) hb F hx

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
