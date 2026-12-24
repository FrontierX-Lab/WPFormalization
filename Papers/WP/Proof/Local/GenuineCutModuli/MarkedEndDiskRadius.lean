import Papers.WP.Proof.Topology.RelativeHomeomorphGerm

/-! Exact rescaling between two prescribed closed marked disks in one
end chart. The angular coordinate and the surrounding surface stay fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric _root_.Topology

namespace WP.Topology.RelativeHomeomorphGerm

open SurfaceMarkedPointMotion (exists_chart_supported_homeomorph)

private def diskRadiusInterpolation (a b R t : ℝ) : ℝ :=
  b + (t-a) / (R-a) * (R-b)

private def diskRadiusScale (a b R t : ℝ) : ℝ :=
  let r := min (max a t) R
  diskRadiusInterpolation a b R r / r

private theorem diskRadiusScale_le (a b R t : ℝ) (ha : a ≤ R) (ht : t ≤ a) :
    diskRadiusScale a b R t = b/a := by
  simp [diskRadiusScale,diskRadiusInterpolation,max_eq_left ht,min_eq_left ha]

private theorem diskRadiusScale_ge (a b R t : ℝ) (ha : a < R) (ht : R ≤ t) (hR : R ≠ 0) :
    diskRadiusScale a b R t = 1 := by
  rw [diskRadiusScale,max_eq_right (ha.le.trans ht),min_eq_right ht,diskRadiusInterpolation,
    div_self (sub_ne_zero.mpr ha.ne'),one_mul,add_sub_cancel,div_self hR]

private theorem diskRadiusScale_mid (a b R t : ℝ) (ha : a ≤ t) (hR : t ≤ R) :
    diskRadiusScale a b R t = diskRadiusInterpolation a b R t / t := by
  simp [diskRadiusScale,max_eq_right ha,min_eq_left hR]

private theorem continuous_diskRadiusScale (a b R : ℝ) (ha : 0 < a) (hR : a < R) :
    Continuous (diskRadiusScale a b R) := by
  let r (t : ℝ) := min (max a t) R
  have hr : Continuous r := (continuous_const.max continuous_id).min continuous_const
  exact ((continuous_const.add ((hr.sub continuous_const).div_const _ |>.mul continuous_const))).div
    hr (fun t => (ha.trans_le (le_min (le_max_left _ _) hR.le)).ne')

private theorem diskRadiusScale_pos (a b R t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hR : a < R) (hS : b < R) : 0 < diskRadiusScale a b R t := by
  have hr : a ≤ min (max a t) R := le_min (le_max_left _ _) hR.le
  apply div_pos _ (ha.trans_le hr)
  unfold diskRadiusInterpolation
  exact add_pos_of_pos_of_nonneg hb
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hr) (sub_pos.mpr hR).le) (sub_pos.mpr hS).le)

private theorem diskRadiusScale_inverse (a b R t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hR : a < R) (hS : b < R) :
    diskRadiusScale b a R (diskRadiusScale a b R t * t) * diskRadiusScale a b R t = 1 := by
  by_cases ht : t ≤ a
  · rw [diskRadiusScale_le a b R t hR.le ht,
      diskRadiusScale_le b a R _ hS.le (by
        have h := mul_le_mul_of_nonneg_left ht (div_nonneg hb.le ha.le)
        rwa [div_mul_cancel₀ _ ha.ne'] at h)]
    field_simp [ha.ne',hb.ne']
  by_cases hRt : t ≤ R
  · have hat : a < t := lt_of_not_ge ht
    let u := diskRadiusInterpolation a b R t
    have hRatio : (t-a) / (R-a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hat.le) (sub_pos.mpr hR).le,
        (div_le_one (sub_pos.mpr hR)).mpr (sub_le_sub_right hRt _)⟩
    have hub : b ≤ u := by
      change b ≤ b + (t-a) / (R-a) * (R-b)
      linarith only [mul_nonneg hRatio.1 (sub_pos.mpr hS).le]
    have huR : u ≤ R := by
      change b + (t-a) / (R-a) * (R-b) ≤ R
      linarith only [mul_le_mul_of_nonneg_right hRatio.2 (sub_pos.mpr hS).le]
    have hu : 0 < u := hb.trans_le hub
    have hpos : 0 < t := ha.trans hat
    rw [diskRadiusScale_mid a b R t hat.le hRt]
    change diskRadiusScale b a R (u / t * t) * (u / t) = 1
    rw [div_mul_cancel₀ _ hpos.ne',diskRadiusScale_mid b a R u hub huR]
    have he : diskRadiusInterpolation b a R u = t := by
      dsimp [u,diskRadiusInterpolation]
      field_simp [(sub_pos.mpr hR).ne',(sub_pos.mpr hS).ne']
      ring
    rw [he]
    field_simp [hpos.ne',hu.ne']
  · have hRt' : R ≤ t := (lt_of_not_ge hRt).le
    have hR0 : R ≠ 0 := (ha.trans hR).ne'
    rw [diskRadiusScale_ge a b R t hR hRt' hR0,one_mul,
      diskRadiusScale_ge b a R t hS hRt' hR0,mul_one]

private def diskRadiusMap (a b R : ℝ) (z : ℂ) : ℂ :=
  diskRadiusScale a b R ‖z‖ • z

private theorem diskRadiusMap_inverse (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hR : a < R) (hS : b < R) :
    LeftInverse (diskRadiusMap b a R) (diskRadiusMap a b R) := by
  intro z
  change diskRadiusScale b a R ‖diskRadiusScale a b R ‖z‖ • z‖ •
    (diskRadiusScale a b R ‖z‖ • z) = z
  rw [norm_smul,
    Real.norm_of_nonneg (diskRadiusScale_pos a b R ‖z‖ ha hb hR hS).le,
    smul_smul,diskRadiusScale_inverse a b R ‖z‖ ha hb hR hS,one_smul]

/-- Rescale one exact concentric closed disk to the other,
fixing every point at and beyond the prescribed outer radius. -/
def markedDiskRadiusHomeomorph (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hR : a < R) (hS : b < R) : ℂ ≃ₜ ℂ where
  toFun := diskRadiusMap a b R
  invFun := diskRadiusMap b a R
  left_inv := diskRadiusMap_inverse a b R ha hb hR hS
  right_inv := diskRadiusMap_inverse b a R hb ha hS hR
  continuous_toFun := ((continuous_diskRadiusScale a b R ha hR).comp continuous_norm).smul continuous_id
  continuous_invFun := ((continuous_diskRadiusScale b a R hb hS).comp continuous_norm).smul continuous_id

theorem markedDiskRadiusHomeomorph_eq_of_ge (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hR : a < R) (hS : b < R) (z : ℂ) (hz : R ≤ ‖z‖) :
    markedDiskRadiusHomeomorph a b R ha hb hR hS z = z := by
  change diskRadiusScale a b R ‖z‖ • z = z
  rw [diskRadiusScale_ge a b R _ hR hz (ha.trans hR).ne',one_smul]

theorem markedDiskRadiusHomeomorph_image_closedBall (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hR : a < R) (hS : b < R) :
    markedDiskRadiusHomeomorph a b R ha hb hR hS '' closedBall (0 : ℂ) a =
      closedBall (0 : ℂ) b := by
  have hImg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hR : a < R) (hS : b < R)
      (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) a) :
      markedDiskRadiusHomeomorph a b R ha hb hR hS z ∈ closedBall (0 : ℂ) b := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖diskRadiusScale a b R ‖z‖ • z‖ ≤ b
    rw [diskRadiusScale_le a b R _ hR.le hz,norm_smul,Real.norm_of_nonneg (div_nonneg hb.le ha.le)]
    exact (mul_le_mul_of_nonneg_left hz (div_nonneg hb.le ha.le)).trans_eq (div_mul_cancel₀ _ ha.ne')
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact hImg a b ha hb hR hS z hz
  · intro z hz
    let H := markedDiskRadiusHomeomorph a b R ha hb hR hS
    exact ⟨H.symm z,hImg b a hb ha hS hR z hz,H.apply_symm_apply z⟩

/-- On the entire original closed inner disk, the supported radial
comparison is the literal positive linear rescaling. -/
theorem markedDiskRadiusHomeomorph_apply_of_mem_closedBall (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hR : a < R) (hS : b < R) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) a) :
    markedDiskRadiusHomeomorph a b R ha hb hR hS z = (b/a) • z := by
  change diskRadiusScale a b R ‖z‖ • z = _
  rw [diskRadiusScale_le a b R _ hR.le (mem_closedBall_zero_iff.mp hz)]

/-- Rescale the original marked chart disks in a compactly supported
ambient homeomorphism, keeping the exact chart and its outside carrier. -/
theorem exists_marked_chart_disk_rescale {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : OpenPartialHomeomorph ℂ X) (a b R : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hR : a < R) (hS : b < R)
    (hChart : closedBall (0 : ℂ) R ⊆ p.source) :
    ∃ G : X ≃ₜ X, EqOn G id (p '' closedBall (0 : ℂ) R)ᶜ ∧
      G '' (p '' closedBall (0 : ℂ) a) = p '' closedBall (0 : ℂ) b := by
  let H := markedDiskRadiusHomeomorph a b R ha hb hR hS
  have hFix : EqOn H id (closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    apply markedDiskRadiusHomeomorph_eq_of_ge a b R ha hb hR hS
    exact (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))).le
  obtain ⟨G,hG,hChartFix⟩ := exists_chart_supported_homeomorph p.symm H _ (isCompact_closedBall _ _)
    hChart hFix
  have hG' : EqOn (G ∘ p) (p ∘ H) (closedBall (0 : ℂ) a) := by
    intro z hz
    have hz' : z ∈ p.source := hChart (closedBall_subset_closedBall hR.le hz)
    change G (p z) = p (H z)
    rw [hChartFix _ (p.map_source hz'),p.left_inv hz',OpenPartialHomeomorph.symm_symm]
  refine ⟨G,hG,?_⟩
  rw [← image_comp, hG'.image_eq, image_comp, markedDiskRadiusHomeomorph_image_closedBall a b R ha hb hR hS]

end WP.Topology.RelativeHomeomorphGerm
