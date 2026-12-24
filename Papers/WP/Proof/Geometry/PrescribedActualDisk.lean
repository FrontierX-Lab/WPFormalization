import Papers.WP.Proof.Geometry.ActualFiniteCutJordanDisk

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Topology.PrescribedSphereExtension

namespace WP.Geometry.HyperbolicModel.FiniteCut

/-- The actual complex sphere, nested into the unchanged actual complex closed disk. -/
def complexSphereNesting : sphere (0 : ℂ) 1 ≃ₜ
    {x : closedBall (0 : ℂ) 1 // x.val ∈ sphere 0 1} where
  toFun x := ⟨⟨x.val, sphere_subset_closedBall x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (A : Set ℍ) (hA : IsClosed A) (p : closedBall (0 : ℂ) 1 ≃ₜ A)
variable (hpF : ∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ frontier A ↔ x.val ∈ sphere 0 1)

/-- The original disk's true entire sphere restriction, with inverse and both continuities. -/
def diskFrontierRestriction : sphere (0 : ℂ) 1 ≃ₜ frontier A :=
  complexSphereNesting.trans ((p.subtype (fun x => (hpF x).symm)).trans
    ((IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : A → ℍ)).homeomorphOfSubsetRange
      (fun z hz => ⟨⟨z, hA.frontier_subset hz⟩, rfl⟩)))

variable (b : sphere (0 : ℂ) 1 ≃ₜ frontier A)

/-- Correct the original disk by a genuine disk automorphism, retaining its actual carrier. -/
def prescribedActualDisk : closedBall (0 : ℂ) 1 ≃ₜ A :=
  (closedBallExtension (b.trans (diskFrontierRestriction A hA p hpF).symm)).trans p

/-- This is an automorphism of the original disk followed by the original p. -/
theorem prescribedActualDisk_factor :
    ∃ a : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      prescribedActualDisk A hA p hpF b = a.trans p :=
  ⟨closedBallExtension (b.trans (diskFrontierRestriction A hA p hpF).symm), rfl⟩

/-- Every prescribed boundary point has its exact value, not merely the same image set. -/
theorem prescribedActualDisk_sphere (z : sphere (0 : ℂ) 1) :
    (prescribedActualDisk A hA p hpF b ⟨z.val, sphere_subset_closedBall z.property⟩).val =
      (b z).val := by
  let e := diskFrontierRestriction A hA p hpF
  let c := b.trans e.symm
  change (p (closedBallExtension c ⟨z.val, sphere_subset_closedBall z.property⟩)).val = _
  have he : closedBallExtension c ⟨z.val, sphere_subset_closedBall z.property⟩ =
      ⟨(c z).val, sphere_subset_closedBall (c z).property⟩ :=
    Subtype.ext (closedBallExtension_sphere c z)
  rw [he]
  change (e (e.symm (b z))).val = (b z).val
  rw [e.apply_symm_apply]

theorem prescribedActualDisk_frontier (x : closedBall (0 : ℂ) 1) :
    (prescribedActualDisk A hA p hpF b x).val ∈ frontier A ↔ x.val ∈ sphere 0 1 := by
  let H := prescribedActualDisk A hA p hpF b
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := b.surjective ⟨(H x).val, hx⟩
    have he : H ⟨z.val, sphere_subset_closedBall z.property⟩ = H x := by
      apply Subtype.ext
      exact (prescribedActualDisk_sphere A hA p hpF b z).trans (congrArg Subtype.val hz)
    exact congrArg Subtype.val (H.injective he) ▸ z.property
  · intro hx
    have he := prescribedActualDisk_sphere A hA p hpF b ⟨x.val, hx⟩
    exact he.symm ▸ (b ⟨x.val, hx⟩).property

theorem prescribedActualDisk_interior (x : closedBall (0 : ℂ) 1) :
    (prescribedActualDisk A hA p hpF b x).val ∈ interior A ↔ x.val ∈ ball 0 1 := by
  rw [← self_sdiff_frontier, mem_sdiff, and_iff_right
    (prescribedActualDisk A hA p hpF b x).property, prescribedActualDisk_frontier]
  simpa only [mem_sphere, mem_ball, dist_zero_right, not_le] using
    (mem_closedBall.mp x.property).lt_iff_ne.symm

end WP.Geometry.HyperbolicModel.FiniteCut
