import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRiemann

/-! Finitely many smaller closed disks cover the whole complex fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable [Smooth C.prestable.projection]
open TopologicalSpace

instance : SecondCountableTopology (Surface hr C) := by
  obtain ⟨S⟩ := Drop.disk_system hr C
  let U := fun j => (diskChart hr C (S.disk j)).source
  have _ (j) : SecondCountableTopology (U j) :=
    (diskChart hr C (S.disk j)).toHomeomorphSourceTarget.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := U)
    (fun j => (diskChart hr C (S.disk j)).open_source)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, z, hz, he⟩ := S.covers ⟨x.point, x.ground⟩
  have hi : (S.disk j).r / 4 ≤ (S.disk j).r := by linarith [(S.disk j).pos]
  exact Set.mem_iUnion.mpr ⟨j, z, ball_subset_ball hi hz, he⟩

instance : CompactSpace (Surface hr C) := by
  obtain ⟨S⟩ := Drop.disk_system hr C
  let K := fun j => closedBall (0 : ℂ) ((S.disk j).r / 4)
  let B := fun j => (diskChart hr C (S.disk j)).symm
  have hi (j) : K j ⊆ (B j).source :=
    closedBall_subset_ball (by linarith [(S.disk j).pos] : (S.disk j).r / 4 < (S.disk j).r)
  have hc : IsCompact (⋃ j, B j '' K j) := isCompact_iUnion fun j =>
    (isCompact_closedBall _ _).image_of_continuousOn ((B j).continuousOn.mono (hi j))
  have he : (⋃ j, B j '' K j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j, z, hz, he⟩ := S.covers ⟨x.point, x.ground⟩
    have hk : z ∈ K j := ball_subset_closedBall hz
    exact Set.mem_iUnion.mpr ⟨j, z, hk, Surface.ext
      ((param_point hr (S.disk j) (hi j hk)).trans he)⟩
  exact ⟨he ▸ hc⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
