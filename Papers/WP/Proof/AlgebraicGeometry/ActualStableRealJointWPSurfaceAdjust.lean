import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceGerm

/-! Simultaneous signed straightening preserving a positive germ and all labels. -/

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

variable [T2Space M] {n : ℕ}

theorem signed_family (a : Fin n → X) (ha : Function.Injective a)
    (E : X ≃ₜ M) {x : X} (h : PositiveGerm E x) (I : Finset (Fin n)) :
    ∃ F : X ≃ₜ M, PositiveGerm F x ∧ (∀ i, F (a i) = E (a i)) ∧
      ∀ i ∈ I, SignedGerm F (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨E, h, fun _ => rfl, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨H, hx, he, hs⟩ := ih
    by_cases hy : a i = x
    · refine ⟨H, hx, he, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hy]
        exact Or.inl hx
      exact hs _ hj
    let S := insert (H x) ((H ∘ a) '' {i}ᶜ)
    have hS : S.Finite := ((toFinite _).image (H ∘ a)).insert _
    have hu : H (a i) ∈ Sᶜ := by
      rintro (h₁ | ⟨j, hj, hh⟩)
      · exact hy (H.injective h₁)
      exact hj (ha (H.injective hh))
    obtain ⟨G, K, s, hk, hku, hg, _, hd⟩ := exists_compact_change_matching_signed_end_germ
      (centered (a i)).symm (centered (H (a i))).symm H Sᶜ hS.isClosed.isOpen_compl
      (center_target _) (center_target _) (by simp) (by simpa)
    let F := H.trans G
    have ho {z : X} (hz : H z ∈ S) : F =ᶠ[𝓝 z] H := by
      have hz' : H z ∈ Kᶜ := fun h' => hku h' hz
      filter_upwards [H.continuous.continuousAt.eventually
        (hk.isClosed.isOpen_compl.eventually_mem hz')] with y hy'
      exact hg hy'
    have hj (j : Fin n) (hne : j ≠ i) : F =ᶠ[𝓝 (a j)] H :=
      ho (Or.inr ⟨j, hne, rfl⟩)
    have ht : Tendsto (centered (a i)) (𝓝 (a i)) (𝓝 0) := by
      simpa only [center_zero] using ((centered (a i)).continuousAt (center_source _)).tendsto
    have hf : F (a i) = H (a i) ∧ SignedGerm F (a i) := by
      apply signed_germ (s := s)
      filter_upwards [ht.eventually hd, (centered (a i)).open_source.eventually_mem
        (center_source _)] with z hz hw
      rwa [(centered (a i)).left_inv hw] at hz
    refine ⟨F, hx.transfer (ho (Or.inl rfl)), fun j => ?_, fun j h' => ?_⟩
    · by_cases hij : j = i
      · rw [hij]
        exact hf.1.trans (he i)
      exact (hj j hij).eq_of_nhds.trans (he j)
    rcases Finset.mem_insert.mp h' with rfl | h'
    · exact hf.2
    exact (hs _ h').transfer (hj j (fun e => hi (e ▸ h')))

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
