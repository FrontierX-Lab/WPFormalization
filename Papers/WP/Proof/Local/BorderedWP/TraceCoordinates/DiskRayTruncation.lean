import Papers.WP.Proof.Topology.LineDisk.ArbitraryEndpointCurve

/-! Truncate an actual ideal ray at its final crossing of a compact disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter
open scoped Topology unitInterval

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.Topology.LineDiskCompactification

/-- The last crossing exists even for a continuous ray that is not embedded. -/
theorem exists_last_disk_ray_level (g : C(ℝ,ℂ)) (p : ℂ) (hp : ‖p‖ = 1)
    (hLimit : Tendsto g atTop (𝓝 p)) (T r : ℝ)
    (hStart : ‖g T‖ < r) (hR : r < 1) :
    ∃ u ≥ T, ‖g u‖ = r ∧ ∀ t > u, r < ‖g t‖ := by
  have hNorm : Tendsto (fun t => ‖g t‖) atTop (𝓝 (1 : ℝ)) := by
    rw [← hp]
    exact hLimit.norm
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hNorm.eventually (eventually_gt_nhds hR))
  let L := max T M
  have hTL : T ≤ L := le_max_left _ _
  have hL : r < ‖g L‖ := hM L (le_max_right _ _)
  let S := Ici T ∩ (fun t => ‖g t‖) ⁻¹' {r}
  have hClosed : IsClosed S := isClosed_Ici.inter
    (isClosed_singleton.preimage (g.continuous.norm))
  have hBound : S ⊆ Icc T L := by
    rintro t ⟨ht, hE⟩
    refine ⟨ht,le_of_not_gt fun h => ?_⟩
    exact (hM t ((le_max_right T M).trans h.le)).ne (mem_singleton_iff.mp hE).symm
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hClosed hBound
  have hNonempty : S.Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hTL g.continuous.norm.continuousOn
      (show r ∈ Icc ‖g T‖ ‖g L‖ from ⟨hStart.le,hL.le⟩)
    exact ⟨t,ht.1,mem_singleton_iff.mpr he⟩
  obtain ⟨u, hu⟩ := hS.exists_isGreatest hNonempty
  refine ⟨u,hu.1.1,mem_singleton_iff.mp hu.1.2,fun t ht => ?_⟩
  by_contra! he
  let N := max t L
  have hTN : t ≤ N := le_max_left _ _
  have hN : r < ‖g N‖ := hM N ((le_max_right T M).trans (le_max_right t L))
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hTN g.continuous.norm.continuousOn
    (show r ∈ Icc ‖g t‖ ‖g N‖ from ⟨he,hN.le⟩)
  exact (not_le_of_gt (ht.trans_le hw.1)) (hu.2 ⟨hu.1.1.trans (ht.le.trans hw.1),mem_singleton_iff.mpr hw'⟩)

private def clampedRay (g : C(ℝ,ℂ)) (u : ℝ) : C(ℝ,ℂ) :=
  ⟨fun t => g (max u t),g.continuous.comp (continuous_const.max continuous_id)⟩

private theorem clampedRay_atBot (g : C(ℝ,ℂ)) (u : ℝ) :
    Tendsto (clampedRay g u) atBot (𝓝 (g u)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot u] with t ht
  change g u = g (max u t)
  rw [max_eq_left ht]

private theorem clampedRay_atTop (g : C(ℝ,ℂ)) (p : ℂ) (u : ℝ)
    (h : Tendsto g atTop (𝓝 p)) : Tendsto (clampedRay g u) atTop (𝓝 p) :=
  h.comp (tendsto_atTop_mono (fun x => le_max_right u x) tendsto_id)

def compactifiedDiskRay (g : C(ℝ,ℂ)) (p : ℂ) (u : ℝ) (h : Tendsto g atTop (𝓝 p)) :
    C(unitInterval, ℂ) :=
  intervalCurveBetween (clampedRay g u) (g u) p (clampedRay_atBot g u) (clampedRay_atTop g p u h)

@[simp]
theorem compactifiedDiskRay_zero (g : C(ℝ,ℂ)) (p : ℂ) (u : ℝ)
    (h : Tendsto g atTop (𝓝 p)) : compactifiedDiskRay g p u h 0 = g u :=
  intervalCurveBetween_zero _ _ _ _ _

@[simp]
theorem compactifiedDiskRay_one (g : C(ℝ,ℂ)) (p : ℂ) (u : ℝ)
    (h : Tendsto g atTop (𝓝 p)) : compactifiedDiskRay g p u h 1 = p :=
  intervalCurveBetween_one _ _ _ _ _

theorem compactifiedDiskRay_before_one (g : C(ℝ,ℂ)) (p : ℂ) (u : ℝ)
    (h : Tendsto g atTop (𝓝 p)) (t : unitInterval) (ht : t ≠ 1) :
    ∃ s ≥ u, compactifiedDiskRay g p u h t = g s := by
  by_cases h0 : t = 0
  · subst t
    exact ⟨u,le_rfl,compactifiedDiskRay_zero _ _ _ _⟩
  · have hIn : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),lt_of_le_of_ne t.property.2 ht⟩
    exact ⟨max u (lineParameter t.val),le_max_left _ _,
      intervalCurveBetween_on_interior _ _ _ _ _ t hIn⟩

/-- Rays on the same actual source parameter remain paired up to the ideal endpoint. -/
theorem compactifiedDiskRay_compare_before_one (g g' : C(ℝ,ℂ)) (p p' : ℂ) (u : ℝ)
    (h : Tendsto g atTop (𝓝 p)) (h' : Tendsto g' atTop (𝓝 p'))
    (t : unitInterval) (ht : t ≠ 1) :
    ∃ s ≥ u, compactifiedDiskRay g p u h t = g s ∧ compactifiedDiskRay g' p' u h' t = g' s := by
  by_cases h0 : t = 0
  · subst t
    exact ⟨u,le_rfl,compactifiedDiskRay_zero _ _ _ _,compactifiedDiskRay_zero _ _ _ _⟩
  · have hIn : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),lt_of_le_of_ne t.property.2 ht⟩
    exact ⟨max u (lineParameter t.val),le_max_left _ _,
      intervalCurveBetween_on_interior _ _ _ _ _ t hIn,intervalCurveBetween_on_interior _ _ _ _ _ t hIn⟩

#print axioms exists_last_disk_ray_level
#print axioms compactifiedDiskRay_compare_before_one

end WP.V5.Local.BorderedWP.TraceCoordinates
