import Papers.WP.Proof.Local.ActualPlanarCapping
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledSphereTopology

/-! Closed genus-zero capping for the exact fixed-boundary planar source. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces
open WP.V5.Spectral.PlanarCutoffs

namespace WP.Topology.PlanarCaps

open private label_chart attach_all same_fiber_chart
    from Papers.WP.Proof.Local.ActualPlanarCapping

private theorem cap_kernel {b : ℕ} (x y : Polygon b) :
    originalCapping x = originalCapping y ↔ SameRim univ x y := by
  constructor
  · intro h
    by_cases hb : x ∈ freeSideSet 0 (b + 1)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
      have he := (planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mpr hk
      exact Or.inr ⟨k, mem_univ _, hk,
        (planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mp (h.symm.trans he)⟩
    · exact Or.inl (eq_of_planarCapping_eq_of_notMem_freeSideSet _ (Nat.succ_pos b) hb h)
  · rintro (rfl | ⟨k, _, hx, hy⟩)
    · rfl
    exact ((planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mpr hx).trans
      ((planarCapping_eq_center_iff _ (Nat.succ_pos b) k _).mpr hy).symm

/-- The original disjoint prescribed closed disks cap every component, including the empty case. -/
theorem actual_closed_planar_boundary_capping : ClosedPlanarBoundaryCapping := by
  intro X top hT K B ι fin _ hM lab D hD hp hs he
  cases h : Nat.card ι with
  | zero =>
    rw [h] at hM
    have hi : IsEmpty ι := by
      by_contra! hn
      exact (Nat.card_pos.ne' h)
    have hr : (K ∪ ⋃ i, range (D i)) = K := by simp
    exact ⟨(Homeomorph.setCongr hr).trans hM.some.homeomorph⟩
  | succ b =>
    rw [h] at hM
    obtain ⟨a, ha, hi, hr, u, hu⟩ := label_chart hM.some
    let j := lab.symm.trans u
    have hlink (i : ι) : range a ∩ range (D i) = a '' rim (j i) := by
      rw [hr, he, ← hu]
      congr 1
      ext p
      exact lab.eq_symm_apply.symm.trans u.injective.eq_iff.symm
    obtain ⟨f, hf, hfr, hk⟩ := attach_all j j.injective D hD hp a ha hi
      (fun i ↦ by rw [hr, hs]) hlink
    rw [hr] at hfr
    rw [j.surjective.range_eq] at hk
    obtain ⟨E⟩ := same_fiber_chart f (originalCapping (b := b)) hf originalCapping_continuous
      (fun x y ↦ (hk x y).trans (cap_kernel x y).symm)
    have hr' := (originalCapping_surjective (b := b)).range_eq
    exact ⟨(Homeomorph.setCongr hfr.symm).trans (E.trans ((Homeomorph.setCongr hr').trans
      ((Homeomorph.Set.univ SphereRepresentative).trans sphereModelHomeomorph.symm)))⟩

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open scoped UpperHalfPlane MatrixGroups

/-- The actual filled sphere for every finite-area surface of geometric genus zero. -/
theorem filled_sphere_genus_zero (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (hg : geometricGenus Γ hf = 0) :
    Nonempty (FilledPoint Γ ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
  actual_filled_sphere_of_core_genus_zero Γ actual_closed_planar_boundary_capping hf hg

end WP.Topology.PlanarCaps
