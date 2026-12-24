import Papers.WP.Proof.Topology.Clutching.MarkedDiskFrames

noncomputable section
namespace WP.Geometry.MarkedFrameInvariance
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy MarkedClutching WP.CircleLift
open Set Topology Bundle OnePoint

instance closedDisk_compactSpace : CompactSpace ClosedDisk := by
  apply isCompact_iff_compactSpace.mp
  have hc := isCompact_closedBall (0 : ℂ) 1
  simp only [Metric.closedBall,dist_zero_right] at hc
  exact hc

lemma closedDiskPatch_continuous (i : Bool) : Continuous (fun z : ClosedDisk => pointPatch i z) :=
  (pointPatch_isOpenEmbedding i).continuous.comp continuous_subtype_val

lemma closedDiskPatch_isCompact (i : Bool) : IsCompact (range (fun z : ClosedDisk => pointPatch i z)) :=
  isCompact_range (closedDiskPatch_continuous i)

lemma closedDiskPatch_isClosed (i : Bool) : IsClosed (range (fun z : ClosedDisk => pointPatch i z)) :=
  (closedDiskPatch_isCompact i).isClosed

/-- These are actual closed disks covering the original compactified projective line. -/
lemma closedDiskPatch_cover (b : PLine) :
    b ∈ range (fun z : ClosedDisk => pointPatch false z) ∪
      range (fun z : ClosedDisk => pointPatch true z) := by
  cases b using OnePoint.rec with
  | infty =>
    right
    refine ⟨⟨0,by simp⟩,?_⟩
    simp [pointPatch,OnePointMobiusTopology.reciprocal_zero]
  | coe z =>
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl ⟨⟨z,hz⟩,rfl⟩
    · right
      have hz' : 1 < ‖z‖ := lt_of_not_ge hz
      have hn : z ≠ 0 := by intro h; norm_num [h] at hz'
      have hw : ‖z⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact (inv_le_one₀ (lt_trans zero_lt_one hz')).mpr hz'.le
      refine ⟨⟨z⁻¹,hw⟩,?_⟩
      simp only [pointPatch,ite_true]
      rw [OnePointMobiusTopology.reciprocal_coe z⁻¹ (inv_ne_zero hn),inv_inv]

/-- Their intersection is precisely the actual equator used by the clutching constructions. -/
lemma closedDiskPatch_intersection :
    range (fun z : ClosedDisk => pointPatch false z) ∩
      range (fun z : ClosedDisk => pointPatch true z) =
        range (fun z : Circle => ((z : ℂ) : PLine)) := by
  ext b
  constructor
  · rintro ⟨⟨z,rfl⟩,w,hw⟩
    change pointPatch true (w : ℂ) = pointPatch false (z : ℂ) at hw
    have hn : (w : ℂ) ≠ 0 := by
      intro h
      have he : pointPatch true w = (OnePoint.infty : PLine) := by
        simp [pointPatch,h,OnePointMobiusTopology.reciprocal_zero]
      rw [he] at hw
      exact OnePoint.coe_ne_infty (z : ℂ) hw.symm
    have he : (z : ℂ) = (w : ℂ)⁻¹ := by
      have hh := hw
      simp only [pointPatch,ite_true,Bool.false_eq_true,ite_false,
        OnePointMobiusTopology.reciprocal_coe (w : ℂ) hn] at hh
      exact (OnePoint.coe_injective hh).symm
    have hp : ‖(z : ℂ)‖ * ‖(w : ℂ)‖ = 1 := by
      rw [he,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    have hz : ‖(z : ℂ)‖ = 1 := le_antisymm z.2 (by
      calc
        1 = ‖(z : ℂ)‖ * ‖(w : ℂ)‖ := hp.symm
        _ ≤ ‖(z : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left w.2 (norm_nonneg _)
        _ = ‖(z : ℂ)‖ := mul_one _)
    refine ⟨⟨z,?_⟩,rfl⟩
    change (z : ℂ) ∈ Metric.sphere 0 1
    exact mem_sphere_zero_iff_norm.mpr hz
  · rintro ⟨z,rfl⟩
    exact ⟨⟨WP.CircleLift.boundaryPoint z,rfl⟩,
      ⟨WP.CircleLift.boundaryPoint z⁻¹,inverse_boundary_base z⟩⟩

end WP.Geometry.MarkedFrameInvariance
