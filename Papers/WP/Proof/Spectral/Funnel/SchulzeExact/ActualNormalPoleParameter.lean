import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedBounds

/-! The original small pole is the continuous right-hand spectral root
of the same actual energy, with compact bounds for the regular operator. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.ModelZeta
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.GoodPantsLowerCount

private def actualPoleRoot (s : ℝ≥0) : ℝ := (1 + Real.sqrt (1 - 4 * modelEnergy s.val)) / 2

/-- The actual right-hand spectral value of the genuine small mode. -/
def actualNormalPoleParameter (s : ℝ≥0) : RightSpectralParameter :=
  ⟨(actualPoleRoot s : ℂ), by
    change 1 / 2 < (actualPoleRoot s : ℂ).re
    rw [Complex.ofReal_re]
    have h := Real.sqrt_pos.mpr (show 0 < 1 - 4 * modelEnergy s.val by
      linarith only [modelEnergy_below_quarter s.val])
    dsimp only [actualPoleRoot]
    linarith only [h]⟩

/-- The exact original pole parameter varies continuously, including at
the cuspidal waist. -/
theorem continuous_actual_normal_pole_parameter : Continuous actualNormalPoleParameter := by
  let F (s : ℝ≥0) := modelEnergy s.val
  have hF : Continuous F := literal_modelEnergy_continuous.comp continuous_subtype_val
  have h : Continuous actualPoleRoot :=
    (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.sub (hF.const_mul _)))).div_const _
  exact (Complex.continuous_ofReal.comp h).subtype_mk _

/-- This spectral value has exactly the original small mode energy. -/
theorem actual_normal_pole_parameter_value (s : ℝ≥0) :
    (actualNormalPoleParameter s).val * (1 - (actualNormalPoleParameter s).val) =
      (modelEnergy s.val : ℂ) := by
  let v := modelEnergy s.val
  have h : 0 ≤ 1 - 4*v := by linarith only [modelEnergy_below_quarter s.val]
  have hs := Real.sq_sqrt h
  change (actualPoleRoot s : ℂ) * (1 - (actualPoleRoot s : ℂ)) = (v : ℂ)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_inj]
  dsimp only [actualPoleRoot]
  change (1 + Real.sqrt (1 - 4*v)) / 2 * (1 - (1 + Real.sqrt (1 - 4*v)) / 2) = v
  nlinarith only [hs]

/-- The same regular original resolvent is uniformly bounded on each
compact waist and spectral window. -/
theorem exists_norm_bound_actual_normal_reduced_resolvent (F : NormalSourceFamily)
    (S : Set ℝ≥0) (Z : Set RightSpectralParameter) (hS : IsCompact S) (hZ : IsCompact Z) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ S, ∀ z ∈ Z, ‖normalSourceReducedResolvent F s z.val‖ ≤ C := by
  obtain ⟨C,hC,hM⟩ := exists_norm_bound_normal_source_reduced_middle F S Z hS hZ
  refine ⟨1 + C,by positivity,?_⟩
  intro s hs z hz
  let S₀ := normalSourceReferenceInverse F s
  let Q := normalSourceReducedResolvent F s z.val
  let M := normalSourceReducedMiddle F s z.val
  have hS₀ : ‖S₀‖ ≤ 1 := (normalSourceReferenceInverse_spec F s).2.1
  have he : Q = S₀.comp (M.comp S₀) + S₀ :=
    sub_eq_iff_eq_add.mp (normal_source_reduced_fixed_inverse_sandwich F s z.val z.property)
  change ‖Q‖ ≤ 1 + C
  rw [he]
  calc
    _ ≤ ‖S₀.comp (M.comp S₀)‖ + ‖S₀‖ := norm_add_le _ _
    _ ≤ ‖S₀‖ * (‖M‖ * ‖S₀‖) + ‖S₀‖ := by
      apply add_le_add_left
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 + C := by
      calc
        _ ≤ 1 * (C * 1) + 1 := by have hbb : ‖M‖ ≤ C := hM s hs z hz; gcongr
        _ = _ := by ring

end WP.V5.Spectral.SchulzeExact
