import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalTwoCuspCoreSpectrum

/-! Support, continuity and boundedness of the original pants decoration in Appendix G. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Stage1.FunnelSmoothFamily
open WP.Geometry.HyperbolicModel ConvexDomain WP.Geometry.HyperbolicCusps
open WP.External.HyperbolicPacking

theorem original_two_cusp_prefix_cutoff (s : Waist) (L : ℝ≥0)
    (hs : 2 * (L : ℝ) < s.val) : originalTwoCuspMeasure s (Iic L) = 0 := by
  classical
  let t : ℝ≥0 := ⟨s.val, s.property.le⟩
  have ht : t ≠ 0 := ne_of_gt (show 0 < t from s.property)
  rw [(original_two_cusp_core_identification s).2.2.2]
  have h := congrArg (fun μ : Measure ℝ≥0 => μ (Iic L)) (original_pants_spectrum_two_sheets t ht)
  rw [Measure.add_apply, Measure.sum_apply _ measurableSet_Iic] at h
  have hz (C : PositivePantsClass) :
      (Measure.dirac (Real.toNNReal (classLength (t : ℝ) C.val))) (Iic L) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    apply Set.indicator_of_notMem
    intro hm
    have hle := (Real.toNNReal_le_iff_le_coe).mp (show
      Real.toNNReal (classLength (t : ℝ) C.val) ≤ L from hm)
    have ha : Active (t : ℝ) C.val := by
      rw [marked_active_iff, and_iff_right ht]
      exact C.property
    exact hs.not_ge ((original_active_class_waist_bound t C.val ha).trans
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  simp only [hz, tsum_zero, add_eq_zero] at h
  exact h.1

theorem original_two_cusp_spectrum_continuity (f : C_c(ℝ≥0, ℝ))
    (L : ℝ≥0) (hf : tsupport f ⊆ Iio L) :
    Continuous (fun s : Waist => ∫ x, f x ∂originalTwoCuspMeasure s) ∧
    (∃ B : ℝ, ∀ s : Waist, |∫ x, f x ∂originalTwoCuspMeasure s| ≤ B) ∧
    (∀ s : Waist, 2 * (L : ℝ) ≤ s.val → (∫ x, f x ∂originalTwoCuspMeasure s) = 0) ∧
    ∀ s : Waist, 2 * (L : ℝ) < s.val → originalTwoCuspMeasure s (Iic L) = 0 := by
  obtain ⟨F, hF, hz, he⟩ := original_two_cusp_finite_spectral_sum f L hf
  let t (s : Waist) : ℝ≥0 := ⟨s.val, s.property.le⟩
  have ht : Continuous t := continuous_subtype_val.subtype_mk _
  have hT (s : Waist) : (∫ x, f x ∂originalTwoCuspMeasure s) = F (t s) := by
    rw [(original_two_cusp_core_identification s).2.2.2]
    exact he (t s) (ne_of_gt (show 0 < t s from s.property))
  simp only [hT]
  refine ⟨hF.comp ht, ?_, ?_, fun s => original_two_cusp_prefix_cutoff s L⟩
  · obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := L + L)).image hF.abs).bddAbove
    refine ⟨max B 0, fun s => ?_⟩
    rcases le_total (t s) (L + L) with h | h
    · exact (hB ⟨t s, ⟨bot_le, h⟩, rfl⟩).trans (le_max_left _ _)
    · rw [hz _ h, abs_zero]
      exact le_max_right _ _
  · intro s hs
    apply hz
    change (L : ℝ) + L ≤ s.val
    rwa [← two_mul]

end WP.V5.Spectral.SchulzeExact
