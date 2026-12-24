import Papers.WP.Proof.Local.ConformalWitness.EmbeddedHalfBoundary.PhysicalBoundary

/-! A homeomorphism to a standard orientable model carries the intrinsic
boundary of the supplied embedded half-atlas to the model boundary. -/

noncomputable section
set_option autoImplicit false

open Set Topology
open scoped Manifold

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

open WP.Topology.StandardOrientable LeanEval.Topology.ClassificationOfSurfaces
open WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary

/-- No boundary compatibility needs to be imposed on the proposed
homeomorphism: both half-atlases recover the same physical frontier. -/
theorem exists_actual_physical_pair_of_orientable_representative {X : Type}
    [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X] (K : Set X)
    [ChartedSpace (EuclideanHalfSpace 2) K]
    (h : Nonempty (K ≃ₜ SphereRepresentative) ∨
      ∃ g b, (1 ≤ g ∨ 1 ≤ b) ∧ Nonempty (K ≃ₜ Quot (OrientableRel g b))) :
    ∃ g b : ℕ, Nonempty (PairModel K (ModelWithCorners.boundary (I := 𝓡∂ 2) K) g b) := by
  have actual (g b : ℕ) (e : K ≃ₜ WP.Topology.StandardOrientable.model g b) :
      Nonempty (PairModel K (ModelWithCorners.boundary (I := 𝓡∂ 2) K) g b) := by
    let B := e ⁻¹' WP.Topology.StandardOrientable.boundary g b
    let E : PairModel K B g b := ⟨e, fun _ => Iff.rfl⟩
    have hB := (pairModel_boundary_eq_physical_frontier K B g b E).trans
      (intrinsic_boundary_eq_frontier K).symm
    exact hB ▸ ⟨E⟩
  rcases h with hs | ⟨g, b, hgb, ⟨e⟩⟩
  · obtain ⟨e⟩ := hs
    exact ⟨0, 0, actual 0 0 (e.trans sphereModelHomeomorph.symm)⟩
  · exact ⟨g, b, actual g b (e.trans (orientableModelHomeomorph g b hgb).symm)⟩

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
