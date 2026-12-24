import Math.Analysis.ODE.UnitHeightHardyDeficit

/-! The constant-mode Hardy deficit and the angular spectral gap bound the
local mass and total energy of a unit cusp above a Dirichlet mean trace. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory

namespace WP.Analysis

/-- A lower bound of one for the angular part controls the mass of the
higher modes. The radial energy remaining after subtraction of the mean
mode is nonnegative on each slice and can also be charged to the deficit. -/
theorem unit_cusp_tail_deficit_controls_collar
    (mean dmean : ℝ → ℂ) (h0 : mean 1 = 0)
    (hMean : ∀ y ∈ Ici (1 : ℝ), HasDerivAt mean (dmean y) y)
    (hDmean : ContinuousOn dmean (Ici (1 : ℝ)))
    (m r a : ℝ → ℝ)
    (hm : IntegrableOn m (Ioi (1 : ℝ)))
    (hr : IntegrableOn r (Ioi (1 : ℝ)))
    (ha : IntegrableOn a (Ioi (1 : ℝ)))
    (hm₀ : ∀ y ∈ Ioi (1 : ℝ), ‖mean y‖ ^ 2 / y ^ 2 ≤ m y)
    (hr₀ : ∀ y ∈ Ioi (1 : ℝ), ‖dmean y‖ ^ 2 ≤ r y)
    (ha₀ : ∀ y ∈ Ioi (1 : ℝ), m y - ‖mean y‖ ^ 2 / y ^ 2 ≤ a y) :
    let D := (∫ t in Ioi (1 : ℝ), r t + a t) - (1 / 4) * ∫ t in Ioi (1 : ℝ), m t
    0 ≤ D ∧ (∫ t in Ioc (1 : ℝ) 2, m t) ≤ 2 * D ∧
      (∫ t in Ioc (1 : ℝ) 2, r t + a t) ≤ 3 * D := by
  intro D
  let m₀ (t : ℝ) := ‖mean t‖ ^ 2 / t ^ 2
  let r₀ (t : ℝ) := ‖dmean t‖ ^ 2
  let m₁ := m - m₀
  let r₁ := r - r₀
  let T := Ioi (1 : ℝ)
  let C := Ioc (1 : ℝ) 2
  have hMeanC : ContinuousOn mean (Ici (1 : ℝ)) := fun y hy =>
    (hMean y hy).continuousAt.continuousWithinAt
  have hm₀M : AEStronglyMeasurable m₀ (volume.restrict T) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((hMeanC.norm.pow 2).div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero 2 (zero_lt_one.trans_le (show 1 ≤ y from hy)).ne')).mono
      Ioi_subset_Ici_self
  have hr₀M : AEStronglyMeasurable r₀ (volume.restrict T) :=
    ((hDmean.norm.pow 2).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hm₀I : IntegrableOn m₀ T := by
    refine hm.mono' hm₀M ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hm₀ y hy
  have hr₀I : IntegrableOn r₀ T := by
    refine hr.mono' hr₀M ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hr₀ y hy
  have hm₁I : IntegrableOn m₁ T := hm.sub hm₀I
  have hr₁I : IntegrableOn r₁ T := hr.sub hr₀I
  have hm₁₀ (y : ℝ) (hy : y ∈ T) : 0 ≤ m₁ y := sub_nonneg.mpr (hm₀ y hy)
  have hr₁₀ (y : ℝ) (hy : y ∈ T) : 0 ≤ r₁ y := sub_nonneg.mpr (hr₀ y hy)
  have haPos (y : ℝ) (hy : y ∈ T) : 0 ≤ a y := (hm₁₀ y hy).trans (ha₀ y hy)
  let D₀ := (∫ t in T, r₀ t) - (1 / 4) * ∫ t in T, m₀ t
  obtain ⟨hD₀, hMass₀, hEnergy₀⟩ :=
    unit_height_hardy_deficit_controls_collar mean dmean h0 hMean hDmean hm₀I hr₀I
  have hTailM : (∫ t in T, m₁ t) ≤ ∫ t in T, a t := by
    exact integral_mono_ae hm₁I ha
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono ha₀)
  have hSub : C ⊆ T := Ioc_subset_Ioi_self
  have hTailR : 0 ≤ ∫ t in T, r₁ t :=
    integral_nonneg_of_ae
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono hr₁₀)
  have hTailA : 0 ≤ ∫ t in T, a t :=
    integral_nonneg_of_ae
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono haPos)
  have hD : D₀ + (∫ t in T, r₁ t) + (3 / 4) * ∫ t in T, a t ≤ D := by
    rw [show (∫ t in T, r₁ t) = (∫ t in T, r t) - ∫ t in T, r₀ t from
      integral_sub hr hr₀I]
    rw [show (∫ t in T, m₁ t) = (∫ t in T, m t) - ∫ t in T, m₀ t from
      integral_sub hm hm₀I] at hTailM
    unfold D
    change D₀ + ((∫ t in T, r t) - ∫ t in T, r₀ t) + (3 / 4) * (∫ t in T, a t) ≤
      (∫ t in T, r t + a t) - (1 / 4) * ∫ t in T, m t
    rw [integral_add hr ha]
    dsimp [D₀]
    linarith
  have hBound {F : ℝ → ℝ} (hI : IntegrableOn F T) (hF : ∀ y ∈ T, 0 ≤ F y) :
      (∫ t in C, F t) ≤ ∫ t in T, F t :=
    setIntegral_mono_set hI
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono hF)
      hSub.eventuallySubset
  have hCoverM : (∫ t in C, m t) ≤ D₀ + ∫ t in T, a t := by
    have hh := (hBound hm₁I hm₁₀).trans hTailM
    rw [show (∫ t in C, m₁ t) = (∫ t in C, m t) - ∫ t in C, m₀ t from
      integral_sub (hm.mono_set hSub) (hm₀I.mono_set hSub)] at hh
    change (∫ t in C, m₀ t) ≤ D₀ at hMass₀
    linarith
  have hCoverE : (∫ t in C, r t + a t) ≤
      3 * D₀ + (∫ t in T, r₁ t) + ∫ t in T, a t := by
    have hh := hBound hr₁I hr₁₀
    rw [show (∫ t in C, r₁ t) = (∫ t in C, r t) - ∫ t in C, r₀ t from
      integral_sub (hr.mono_set hSub) (hr₀I.mono_set hSub)] at hh
    have hhA := hBound ha haPos
    rw [integral_add (hr.mono_set hSub) (ha.mono_set hSub)]
    change (∫ t in C, r₀ t) ≤ 3 * D₀ at hEnergy₀
    linarith
  change 0 ≤ D₀ at hD₀
  exact ⟨by linarith, hCoverM.trans (by linarith), hCoverE.trans (by linarith)⟩

end WP.Analysis
