import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTranslation

/-! Cuff shifts carry wall events and their earliest time to the corresponding shifted events. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

theorem shift_event {g : G} {x : ℝ} (ha : same (matrix o ho i g) (diagonal x))
    (hg : move hG g i = i) (j : BoundaryWall U) (s t : ℝ) (h : event hG o ho i j s t) :
    event hG o ho i (move hG g j) (s + x) t := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro he
    exact h.1 ((wallTranslate_bijective G U hG g).injective (hg.trans he))
  rcases h.2.2 with hj|⟨k, rfl, v, hv, hvt, he⟩
  · exact Or.inl ⟨_, hj, ray_shift o ho i ha s t⟩
  refine Or.inr ⟨g * k * g⁻¹, ?_, v, hv, hvt, ?_⟩
  · have hi : move hG g⁻¹ i = i := by
      simpa only [hg] using move_inv hG g i
    rw [move_mul, hi, move_mul]
  rw [← ray_shift o ho i ha, ← ray_shift o ho i ha, mul_smul, inv_smul_smul, mul_smul, he]

theorem shift_event_iff {g : G} {x : ℝ} (ha : same (matrix o ho i g) (diagonal x))
    (hg : move hG g i = i) (j : BoundaryWall U) (s t : ℝ) :
    event hG o ho i j s t ↔ event hG o ho i (move hG g j) (s + x) t := by
  refine ⟨shift_event hG o ho i ha hg j s t, fun h => ?_⟩
  have hi : move hG g⁻¹ i = i := by simpa only [hg] using move_inv hG g i
  have he : same (matrix o ho i g⁻¹) (diagonal (-x)) := by
    rw [← matrix_inv, ← diagonal_inv]
    rcases ha with he|he
    · exact Or.inl (congrArg Inv.inv he)
    exact Or.inr ((congrArg Inv.inv he).trans (specialLinear_inv_neg _))
  simpa only [move_inv, add_neg_cancel_right] using shift_event hG o ho i he hi _ _ _ h

theorem shift_first {g : G} {x : ℝ} (ha : same (matrix o ho i g) (diagonal x))
    (hg : move hG g i = i) (j : BoundaryWall U) (s : ℝ) (h : first (event hG o ho i) j s) :
    first (event hG o ho i) (move hG g j) (s + x) := by
  obtain ⟨t, ht, hm⟩ := h
  refine ⟨t, shift_event hG o ho i ha hg _ _ _ ht, fun k v hv => ?_⟩
  obtain ⟨l, rfl⟩ := (wallTranslate_bijective G U hG g).surjective k
  exact hm l v ((shift_event_iff hG o ho i ha hg l s v).mpr hv)

theorem shift_region {g : G} {x : ℝ} (ha : same (matrix o ho i g) (diagonal x))
    (hg : move hG g i = i) (j : BoundaryWall U) :
    region (event hG o ho i) (move hG g j) =
      (fun s => s + x) '' region (event hG o ho i) j := by
  ext s
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨s - x, ⟨t, (shift_event_iff hG o ho i ha hg j (s - x) t).mpr ?_⟩,
      sub_add_cancel _ _⟩
    rwa [sub_add_cancel]
  rintro ⟨s, ⟨t, ht⟩, rfl⟩
  exact ⟨t, (shift_event_iff hG o ho i ha hg j s t).mp ht⟩

end WP.Geometry.HyperbolicGaps.Normal
