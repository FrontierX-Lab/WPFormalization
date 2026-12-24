import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceCrosscap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceConnected
import Papers.WP.Proof.External.CompactOrientedSubsurfaceClassification
import Papers.WP.Proof.Geometry.ActualCoreHalfPlaneAtlas

/-! The actual analytic surface has a closed orientable model with a unique topological genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface

open WP.Geometry.HyperbolicCusps WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary
open _root_.LeanEval.Topology.ClassificationOfSurfaces
open Physical.Holonomy.Goldman.Periods.Filling.Developing

theorem closed_model (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M] :
    ∃ p : ℕ, Nonempty (M ≃ₜ WP.Topology.StandardOrientable.model p 0) := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) ℂ :=
    complexHalfPlaneInterior_isOpenEmbedding.singletonChartedSpace
  let _ := ChartedSpace.comp (EuclideanHalfSpace 2) ℂ M
  rcases classification_of_surfaces M with hs | ⟨p, b, h⟩
  · obtain ⟨e⟩ := hs
    exact ⟨0, ⟨e.trans sphereModelHomeomorph.symm⟩⟩
  rcases h with ⟨hv, ⟨e⟩⟩ | ⟨hp, hn⟩
  · let F := e.trans (orientableModelHomeomorph p b hv).symm
    let V : Set M := Set.univ
    let E := (Homeomorph.Set.univ M).trans F
    let B := E ⁻¹' (WP.Topology.StandardOrientable.boundary p b)
    let K : PairModel V B p b := ⟨E, fun _ => Iff.rfl⟩
    have hB : B = ∅ := by
      rw [pairModel_boundary_eq_physical_frontier_complex V B p b K]
      simp [V]
    have hb : b = 0 := by
      rw [← K.boundary_components_card, hB]
      let _ : IsEmpty (ConnectedComponents (∅ : Set V)) :=
        ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
      exact Nat.card_of_isEmpty
    exact ⟨p, hb ▸ Nonempty.intro F⟩
  exact (no_crosscap p b hp hn).elim

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection]

/-- The topological genus is determined by the actual singular Euler characteristic. -/
theorem classified :
    ∃! p : ℕ,
      Nonempty (Surface hr C ≃ₜ WP.Topology.StandardOrientable.model p 0) := by
  let _ := connected hr C
  obtain ⟨p, ⟨e⟩⟩ := closed_model (Surface hr C)
  refine ⟨p, ⟨e⟩, ?_⟩
  rintro q ⟨f⟩
  have hp := (singularEuler_homeomorph e).trans (model_singular_euler p 0)
  have hq := (singularEuler_homeomorph f).trans (model_singular_euler q 0)
  omega

theorem model_iff (p : ℕ) :
    Nonempty (Surface hr C ≃ₜ WP.Topology.StandardOrientable.model p 0) ↔
      singularEuler (Surface hr C) = (2 : ℤ) - 2 * (p : ℤ) := by
  constructor
  · rintro ⟨f⟩
    simpa using (singularEuler_homeomorph f).trans (model_singular_euler p 0)
  intro hp
  obtain ⟨q, ⟨e⟩, _⟩ := classified hr C
  have hq := (singularEuler_homeomorph e).trans (model_singular_euler q 0)
  have h : p = q := by omega
  exact h.symm ▸ Nonempty.intro e

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
