import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Uniform Sobolev control of a shrinking physical height cutoff when the
literal constant mode vanishes at the truncating horocycle. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- Smooth cutoff which rises from zero to one on the actual height interval `[Y,Y+d]`. -/
def smoothCuspHeightCutoff (Y d y : ℝ) : ℝ := Real.smoothTransition ((y-Y)/d)

theorem smooth_cusp_height_cutoff_contDiff (Y d : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (smoothCuspHeightCutoff Y d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)

theorem smooth_cusp_height_cutoff_zero {Y d y : ℝ} (hd : 0 < d) (hy : y ≤ Y) :
    smoothCuspHeightCutoff Y d y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd.le)

theorem smooth_cusp_height_cutoff_one {Y d y : ℝ} (hd : 0 < d) (hy : Y+d ≤ y) :
    smoothCuspHeightCutoff Y d y = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

private theorem exists_smooth_transition_derivative_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ B := by
  have hs : ContDiff ℝ 1 (Real.smoothTransition : ℝ → ℝ) := Real.smoothTransition.contDiff
  have hC : Continuous (fun t : ℝ => ‖deriv Real.smoothTransition t‖) :=
    (hs.continuous_deriv (by norm_num)).norm
  obtain ⟨t,ht,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hC.continuousOn
  refine ⟨‖deriv Real.smoothTransition t‖,norm_nonneg _,fun y => ?_⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · exact hMax hy
  have hE : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 y] fun _ => c := by
    by_cases h : y < 0
    · refine ⟨0,?_⟩
      filter_upwards [Iio_mem_nhds h] with u hu
      exact Real.smoothTransition.zero_of_nonpos hu.le
    · have h' : 1 < y := lt_of_not_ge fun hy' => hy ⟨le_of_not_gt h,hy'⟩
      refine ⟨1,?_⟩
      filter_upwards [Ioi_mem_nhds h'] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
  obtain ⟨c,hc⟩ := hE
  rw [hc.deriv_eq,deriv_const,norm_zero]
  exact norm_nonneg _

private theorem hasDerivAt_smooth_cusp_height_cutoff (Y d y : ℝ) :
    HasDerivAt (smoothCuspHeightCutoff Y d)
      (deriv Real.smoothTransition ((y-Y)/d) / d) y := by
  have hs : ContDiff ℝ 1 (Real.smoothTransition : ℝ → ℝ) := Real.smoothTransition.contDiff
  exact ((hs.differentiable (by norm_num) _).hasDerivAt.comp y
    ((hasDerivAt_id y).sub_const Y |>.div_const d)).congr_deriv (by simp [div_eq_mul_inv])

/-- A fixed bound controls the entire first derivative of the smooth cutoff
of a mode that vanishes at `Y`, uniformly as the width shrinks to zero. -/
theorem exists_uniform_smooth_cusp_seam_profile_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Y d C : ℝ) (f : ℝ → ℂ), 0 < d → 0 ≤ C →
      f Y = 0 → (∀ y ∈ Icc Y (Y+1), DifferentiableAt ℝ f y ∧ ‖deriv f y‖ ≤ C) →
      ∀ y ∈ Icc Y (Y+1),
        ‖(smoothCuspHeightCutoff Y d y : ℂ) * f y‖ ≤ C ∧
        ‖deriv (fun t => (smoothCuspHeightCutoff Y d t : ℂ) * f t) y‖ ≤ (B+1)*C := by
  obtain ⟨B,hB,hBound⟩ := exists_smooth_transition_derivative_bound
  refine ⟨B,hB,?_⟩
  intro Y d C f hd hC hf hF y hy
  have hFmass (t : ℝ) (ht : t ∈ Icc Y (Y+1)) : ‖f t‖ ≤ C*(t-Y) := by
    simpa [hf] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hF u hu).1.hasDerivAt.hasDerivWithinAt)
      (fun u hu => (hF u (Ico_subset_Icc_self hu)).2) t ht
  have hχ : ‖(smoothCuspHeightCutoff Y d y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,smoothCuspHeightCutoff,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hDiff := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_smooth_cusp_height_cutoff Y d y)).mul (hF y hy).1.hasDerivAt
  change HasDerivAt (fun t => (smoothCuspHeightCutoff Y d t : ℂ) * f t) _ y at hDiff
  have hDerivProduct :
      ‖((deriv Real.smoothTransition ((y-Y)/d) / d : ℝ) : ℂ) * f y‖ ≤ B*C := by
    by_cases h : y ≤ Y+d
    · have hg : ‖f y‖ ≤ C*d := (hFmass y hy).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)
      rw [norm_mul,Complex.norm_real,norm_div,Real.norm_of_nonneg hd.le]
      calc
        _ ≤ (B/d) * (C*d) := mul_le_mul
          (div_le_div_of_nonneg_right (hBound _) hd.le) hg (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    · have hN : smoothCuspHeightCutoff Y d =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with t ht
        exact smooth_cusp_height_cutoff_one hd ht.le
      have hD := hN.deriv_eq
      rw [deriv_const,(hasDerivAt_smooth_cusp_height_cutoff Y d y).deriv] at hD
      simpa only [hD,Complex.ofReal_zero,zero_mul,norm_zero] using mul_nonneg hB hC
  constructor
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
      ((hFmass y hy).trans (by nlinarith only [hy.2,hC]))
  · rw [hDiff.deriv]
    have hSecond : ‖(smoothCuspHeightCutoff Y d y : ℂ) * deriv f y‖ ≤ C := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans (hF y hy).2
    have hTri := norm_add_le
      (((deriv Real.smoothTransition ((y-Y)/d) / d : ℝ) : ℂ) * f y)
      ((smoothCuspHeightCutoff Y d y : ℂ) * deriv f y)
    change ‖_ * f y + _ * deriv f y‖ ≤ _
    exact hTri.trans ((add_le_add hDerivProduct hSecond).trans_eq (by ring))

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
