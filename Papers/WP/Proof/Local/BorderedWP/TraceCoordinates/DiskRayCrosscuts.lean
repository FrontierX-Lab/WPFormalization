import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.DiskRayTruncation
import Papers.WP.Proof.Topology.Crosscut.UnitDiskContinuousCrossing
import Papers.WP.Proof.Geometry.DeterminantGeometry

/-! Disjoint chord connections of four truncated ideal rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Metric Filter
open scoped Topology unitInterval

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.Geometry.EuclideanConvexFan

def diskChordPath (x y : ℂ) : Path x y where
  toFun t := AffineMap.lineMap x y t.val
  continuous_toFun := AffineMap.lineMap_continuous.comp continuous_subtype_val
  source' := AffineMap.lineMap_apply_zero _ _
  target' := AffineMap.lineMap_apply_one _ _

theorem diskChordPath_range (x y : ℂ) :
    range (diskChordPath x y) = segment ℝ x y := by
  rw [segment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val,t.property,rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

private theorem orient_lineMap (a b c d : ℂ) (t : ℝ) :
    orient a b (AffineMap.lineMap c d t) =
      (1-t) * orient a b c + t * orient a b d := by
  simp [AffineMap.lineMap_apply, orient, cross, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im]
  ring

theorem disjoint_segments_of_same_side (a b c d : ℂ)
    (h : 0 < orient a b c * orient a b d) : Disjoint (segment ℝ a b) (segment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  rw [segment_eq_image_lineMap] at hw hw'
  obtain ⟨s, hs, rfl⟩ := hw
  obtain ⟨t, ht, he⟩ := hw'
  have h₁ : orient a b (AffineMap.lineMap a b s) = 0 := by
    rw [orient_lineMap]
    simp [orient, cross, mul_comm]
  have h₂ := orient_lineMap a b c d t
  rw [he,h₁] at h₂
  rcases mul_pos_iff.mp h with hh | hh
  · rcases lt_or_eq_of_le ht.2 with htl | htl
    · have hf := mul_pos (sub_pos.mpr htl) hh.1
      have hg := mul_nonneg ht.1 hh.2.le
      linarith only [h₂,hf,hg]
    · rw [htl] at h₂
      linarith only [h₂,hh.2]
  · rcases lt_or_eq_of_le ht.2 with htl | htl
    · have hf := mul_neg_of_pos_of_neg (sub_pos.mpr htl) hh.1
      have hg := mul_nonpos_of_nonneg_of_nonpos ht.1 hh.2.le
      linarith only [h₂,hf,hg]
    · rw [htl] at h₂
      linarith only [h₂,hh.2]

private theorem segments_meet_sphere_only_at_ends {x y : ℂ} {r : ℝ}
    (hr : 0 < r) (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    {z : ℂ} (hz : z ∈ segment ℝ x y) (hle : r ≤ ‖z‖) : z = x ∨ z = y := by
  by_cases he : x = y
  · subst y
    exact Or.inl (by simpa only [segment_same, mem_singleton_iff] using hz)
  by_contra! h
  have hz' : z ∈ openSegment ℝ x y := by
    rw [← insert_endpoints_openSegment] at hz
    simpa [h.1,h.2] using hz
  have hx' : x ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr hx.le
  have hy' : y ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr hy.le
  have hIn := (strictConvex_closedBall ℝ (0 : ℂ) r).openSegment_subset hx' hy' he hz'
  rw [interior_closedBall _ hr.ne'] at hIn
  exact hle.not_gt (mem_ball_zero_iff.mp hIn)

private theorem segment_disjoint_ray_of_disjoint_ends {r : ℝ} (hr : 0 < r)
    {x y : ℂ} (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (T : Set ℂ) (hxT : x ∉ T) (hyT : y ∉ T)
    (hOutside : ∀ z ∈ T, r ≤ ‖z‖) : Disjoint (segment ℝ x y) T := by
  apply Set.disjoint_left.mpr
  intro z hz ht
  rcases segments_meet_sphere_only_at_ends hr hx hy hz (hOutside z ht) with rfl | rfl
  · exact hxT ht
  · exact hyT ht

def joinDiskRays {a x y b : ℂ} (α : Path x a) (γ : Path x y) (β : Path y b) : Path a b :=
  (α.symm.trans γ).trans β

theorem joinDiskRays_range {a x y b : ℂ} (α : Path x a) (γ : Path x y) (β : Path y b) :
    range (joinDiskRays α γ β) = range α ∪ range γ ∪ range β := by
  simp only [joinDiskRays, Path.trans_range, Path.symm_range]

/-- All points of the joined track except its named endpoints lie in the open disk. -/
theorem joinDiskRays_interior {a x y b : ℂ} (α : Path x a) (γ : Path x y) (β : Path y b)
    (hα : ∀ t ≠ 1, ‖α t‖ < 1) (hγ : ∀ t, ‖γ t‖ < 1) (hβ : ∀ t ≠ 1, ‖β t‖ < 1)
    (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    ‖joinDiskRays α γ β t‖ < 1 := by
  rw [joinDiskRays, Path.trans_apply]
  split_ifs with h
  · rw [Path.trans_apply]
    split_ifs with hh
    · rw [Path.symm_apply]
      apply hα
      intro he
      have ht0 : (0 : ℝ) < t.val := ht.1
      have hv := congrArg Subtype.val he
      change 1 - 2 * (2 * t.val) = 1 at hv
      linarith
    · exact hγ _
  · apply hβ
    intro he
    have ht1 : t.val < (1 : ℝ) := ht.2
    have hv := congrArg Subtype.val he
    change 2 * t.val - 1 = 1 at hv
    linarith

/-- Joining four separated tails to noncrossing chords produces disjoint complete tracks. -/
theorem paired_joinDiskRays_disjoint {r : ℝ} (hr : 0 < r)
    (p z : Fin 4 → ℂ) (tail : ∀ i, Path (z i) (p i))
    (hZ : ∀ i, ‖z i‖ = r) (hTail : Pairwise (fun i j => Disjoint (range (tail i)) (range (tail j))))
    (hOut : ∀ i t, r ≤ ‖tail i t‖)
    (hSide : 0 < orient (z 0) (z 1) (z 2) * orient (z 0) (z 1) (z 3)) :
    Disjoint (range (joinDiskRays (tail 0) (diskChordPath (z 0) (z 1)) (tail 1)))
      (range (joinDiskRays (tail 2) (diskChordPath (z 2) (z 3)) (tail 3))) := by
  have hPoint {i j : Fin 4} (hij : i ≠ j) : z i ∉ range (tail j) := by
    exact fun hz => disjoint_left.mp (hTail hij) ⟨0,(tail i).source⟩ hz
  have hT_Seg {i j k : Fin 4} (hi : i ≠ k) (hj : j ≠ k) :
      Disjoint (segment ℝ (z i) (z j)) (range (tail k)) :=
    segment_disjoint_ray_of_disjoint_ends hr (hZ i) (hZ j) _ (hPoint hi) (hPoint hj) (by
      rintro _ ⟨t,rfl⟩
      exact hOut k t)
  rw [joinDiskRays_range, joinDiskRays_range, diskChordPath_range, diskChordPath_range]
  simp only [disjoint_union_left, disjoint_union_right]
  exact ⟨⟨⟨⟨hTail (by decide), hT_Seg (i := 0) (j := 1) (k := 2) (by decide) (by decide)⟩,
        hTail (by decide)⟩,
      ⟨⟨(hT_Seg (i := 2) (j := 3) (k := 0) (by decide) (by decide)).symm,
        disjoint_segments_of_same_side _ _ _ _ hSide⟩,
        (hT_Seg (i := 2) (j := 3) (k := 1) (by decide) (by decide)).symm⟩⟩,
    ⟨⟨hTail (by decide), hT_Seg (i := 0) (j := 1) (k := 3) (by decide) (by decide)⟩,
      hTail (by decide)⟩⟩

#print axioms paired_joinDiskRays_disjoint

end WP.V5.Local.BorderedWP.TraceCoordinates
