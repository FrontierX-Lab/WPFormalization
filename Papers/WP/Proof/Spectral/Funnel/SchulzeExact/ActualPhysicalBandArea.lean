import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWidthOnePeriodHilbert

/-! The compact original transition band has the same fixed physical
measure inside the complete cylinder and the complete width-one cusp. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- Restriction of the signed model to its true compact radial band. -/
theorem literal_pinching_full_area_restrict_band (A B : ℝ) :
    literalPinchingFullArea.restrict (Icc A B ×ˢ (univ : Set ℝ)) = literalPinchingBandArea A B := by
  unfold literalPinchingFullArea literalPinchingBandArea
  rw [← Measure.prod_restrict,Measure.restrict_univ]

/-- A positive reciprocal-height transition keeps the same band
measure when the original full cylinder opens to the half-cusp. -/
theorem literal_pinching_open_area_restrict_band (A B : ℝ) (hA : 0 < A) :
    fixedPositiveCuspPeriodArea.restrict (Icc A B ×ˢ (univ : Set ℝ)) = literalPinchingBandArea A B := by
  unfold fixedPositiveCuspPeriodArea literalPinchingBandArea
  rw [← Measure.prod_restrict,Measure.restrict_restrict measurableSet_Icc,
    Measure.restrict_univ]
  have hU : Icc A B ⊆ Ioi (0 : ℝ) := fun _ h => hA.trans_le h.1
  rw [inter_eq_left.mpr hU]

/-- The fixed true band measure is carried by the common compact closed
area rectangle even though its selected angular period is half-open. -/
theorem literal_pinching_band_area_ae_mem_compact (A B : ℝ) :
    ∀ᵐ x ∂literalPinchingBandArea A B, x ∈ Icc A B ×ˢ Icc (0 : ℝ) 1 := by
  unfold literalPinchingBandArea
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)).mono
    (fun _ hx => ⟨hx.1,Ico_subset_Icc_self hx.2⟩)

end WP.V5.Spectral.SchulzeExact
