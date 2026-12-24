import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalTwoCuspSpectrumMeasure

/-! A single finite spectral sum on the entire positive waist axis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.V5.Spectral.FunnelWaistBorel

theorem original_two_cusp_global_catalogue (L : ℝ) :
    ∃ S : Finset PositivePantsClass,
      ∀ (s : ℝ≥0) (C : PositivePantsClass), classLength (s : ℝ) C.val ≤ L → C ∈ S := by
  classical
  have h := (finite_retained_short_marked_classes L).union
    (Set.finite_range pinchingClass)
  have h' := h.preimage
    (show Injective (fun c : PositivePantsClass => c.val) from Subtype.val_injective).injOn
  refine ⟨h'.toFinset, fun s C hC => h'.mem_toFinset.mpr ?_⟩
  rcases C.property with h0 | ⟨b, hb⟩
  · exact Or.inl ⟨h0, s, hC⟩
  · exact Or.inr ⟨b, hb.symm⟩

theorem original_two_cusp_finite_spectral_sum (f : C_c(ℝ≥0, ℝ))
    (L : ℝ≥0) (hf : tsupport f ⊆ Iio L) :
    ∃ F : ℝ≥0 → ℝ, Continuous F ∧ (∀ s, L + L ≤ s → F s = 0) ∧
      ∀ s : ℝ≥0, s ≠ 0 → (∫ x, f x ∂originalPantsSpectrum s) = F s := by
  classical
  obtain ⟨S, hS⟩ := original_two_cusp_global_catalogue L
  let φ (s : ℝ≥0) (C : PositivePantsClass) := f (Real.toNNReal (classLength (s : ℝ) C.val))
  let F (s : ℝ≥0) := (∑ C ∈ S, φ s C) / 2
  have hlt (s : ℝ≥0) (C : PositivePantsClass) (h : φ s C ≠ 0) :
      classLength (s : ℝ) C.val < L := by
    have ht : Real.toNNReal (classLength (s : ℝ) C.val) < L := hf (subset_tsupport f h)
    exact (Real.le_coe_toNNReal _).trans_lt ht
  refine ⟨F, ?_, ?_, ?_⟩
  · refine Continuous.div_const (continuous_finsetSum _ (fun C _ => ?_)) _
    exact f.continuous.comp (continuous_real_toNNReal.comp
      (marked_length_continuous (classWord C.val)))
  · intro s hs
    have hz (C : PositivePantsClass) : φ s C = 0 := by
      by_contra h
      have hL : 0 < L := lt_of_le_of_lt bot_le (show
        Real.toNNReal (classLength (s : ℝ) C.val) < L from hf (subset_tsupport f h))
      have hs' : s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hs)
      have ha : Active (s : ℝ) C.val := by
        rw [marked_active_iff]
        exact C.property.imp_right fun hh => ⟨hs', hh⟩
      have ht := original_active_class_waist_bound s C.val ha
      have hlt' := hlt s C h
      have hss : (L : ℝ) + L ≤ s := by exact_mod_cast hs
      linarith
    simp [F, hz]
  · intro s hs
    have hi : Integrable f (originalPantsSpectrum s) := f.integrable
    have hsum := hi.add_measure hi
    rw [original_pants_spectrum_two_sheets s hs] at hsum
    have he : (∫ x, f x ∂originalPantsSpectrum s) + (∫ x, f x ∂originalPantsSpectrum s) =
        ∑ C ∈ S, φ s C := by
      rw [← integral_add_measure hi hi, original_pants_spectrum_two_sheets s hs,
        integral_sum_measure hsum]
      simp only [integral_dirac]
      apply tsum_eq_sum
      intro C hC
      by_contra h
      exact hC (hS s C (hlt s C h).le)
    dsimp only [F]
    linarith

end WP.V5.Spectral.SchulzeExact
