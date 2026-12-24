import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! The complete marked model uses one soft signed-area coefficient
both before and after pinching. An ordinary cusp uses the same original
height cutoff, expressed in its reciprocal physical area. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

private theorem exterior_squared_complement_bound (A B r : ℝ) :
    ‖1 - physicalEndExteriorCutoff A B r ^ 2‖ ≤ 1 := by
  have hOne := physical_end_cutoffs_sq_add A B r
  have hPos : 0 ≤ 1 - physicalEndExteriorCutoff A B r ^ 2 := by
    linarith only [hOne,sq_nonneg (physicalEndInteriorCutoff A B r)]
  rw [Real.norm_of_nonneg hPos]
  exact sub_le_self _ (sq_nonneg _)

/-- The marked waist's retained half and its zero cusp use this same
weight in the orientation where that half has positive area variable. -/
def signedAreaGreenComplementWeight (left right a : ℝ) : ℝ :=
  1 - physicalEndExteriorCutoff left right (-a)^2

theorem signed_area_green_complement_weight
    (left right : ℝ) (h : left < right) :
    Continuous (signedAreaGreenComplementWeight left right) ∧
      (∀ a, ‖signedAreaGreenComplementWeight left right a‖ ≤ 1) ∧
      ∀ a ≤ -right, signedAreaGreenComplementWeight left right a = 0 := by
  refine ⟨continuous_const.sub
    (((physical_end_cutoffs_contDiff left right).1.continuous.comp continuous_neg).pow 2), ?_,?_⟩
  · intro a
    exact exterior_squared_complement_bound left right (-a)
  · intro a ha
    unfold signedAreaGreenComplementWeight
    rw [(physical_end_cutoffs_right h (by linarith : right ≤ -a)).1,one_pow,sub_self]

/-- The ordinary height profile has a continuous extension in the exact
area variable, using its constant deep plateau before the first cutoff. -/
def unitCuspGreenComplementWeight (left right a : ℝ) : ℝ :=
  1 - physicalEndExteriorCutoff left right ((max right⁻¹ a)⁻¹)^2

theorem unit_cusp_green_complement_weight
    (left right : ℝ) (hRight : 0 < right) (h : left < right) :
    Continuous (unitCuspGreenComplementWeight left right) ∧
      (∀ a, ‖unitCuspGreenComplementWeight left right a‖ ≤ 1) ∧
      (∀ a ≤ right⁻¹, unitCuspGreenComplementWeight left right a = 0) ∧
      ∀ a > 0, unitCuspGreenComplementWeight left right a =
        1 - physicalEndExteriorCutoff left right (a⁻¹)^2 := by
  have hCont : Continuous (fun a : ℝ => (max right⁻¹ a)⁻¹) :=
    (continuous_const.max continuous_id).inv₀
      (fun a => ((inv_pos.mpr hRight).trans_le (le_max_left _ a)).ne')
  have hL (a : ℝ) (ha : a ≤ right⁻¹) : unitCuspGreenComplementWeight left right a = 0 := by
    unfold unitCuspGreenComplementWeight
    rw [max_eq_left ha,inv_inv,(physical_end_cutoffs_right h le_rfl).1,one_pow,sub_self]
  refine ⟨continuous_const.sub (((physical_end_cutoffs_contDiff left right).1.continuous.comp
    hCont).pow 2),fun a => exterior_squared_complement_bound left right _,hL,?_⟩
  intro a ha
  by_cases ha' : a ≤ right⁻¹
  · rw [hL a ha',(physical_end_cutoffs_right h ?_).1,one_pow,sub_self]
    rw [← inv_inv right]
    exact (inv_le_inv₀ (inv_pos.mpr hRight) ha).mpr ha'
  · unfold unitCuspGreenComplementWeight
    rw [max_eq_right (le_of_not_ge ha')]

end WP.V5.Spectral.SchulzeExact
