import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourFiniteWedge
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedFamilyLeading
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Actual jump integrability requires no numerical Stokes value. The proved
nonzero symbolic jump gives exponential domination and all polynomial moments. -/
noncomputable section
namespace WP.Analysis.PainleveContourActual
open Complex Set Filter MeasureTheory PainleveGIKMActual PainleveOrderedJumpActual
open WP.External.PainleveAnalytic hiding action
open scoped Topology
local notation "A" => PainleveNativeActual.action

lemma exists_actual_jump_exponential_tail :
    ∃ C R : ℝ, 0 < C ∧ 1 < R ∧ ∀ t : ℝ, R ≤ t →
      ‖family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)‖ ≤ C * Real.exp (-A * t) := by
  obtain ⟨C, R, hC, _hR, hlead⟩ := ordered_family_leading_symbolic
  refine ⟨(C + 1) * ‖piStokesMultiplier‖, max R 1 + 1,
    mul_pos (by positivity) (norm_pos_iff.mpr piStokesMultiplier_ne_zero),
    by linarith [le_max_right R 1], ?_⟩
  intro t ht
  have ht1 : 1 < t := by linarith [le_max_right R 1]
  have htR : R < t := by linarith [le_max_left R 1]
  have hZ : 0 < t ^ 2 := by positivity
  have hZ1 : 1 ≤ t ^ 2 := by nlinarith
  have hZR : R ≤ t ^ 2 := by nlinarith
  let d : ℂ := piStokesMultiplier * exp (-((A * Real.rpow (t ^ 2) (5 / 4) : ℝ) : ℂ)) *
    (Real.rpow (t ^ 2) (-1 / 8) : ℂ)
  have hd : d ≠ 0 := mul_ne_zero
    (mul_ne_zero piStokesMultiplier_ne_zero (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hZ _).ne')
  have hp : Real.rpow (t ^ 2) (-5 / 4) ≤ 1 := by
    simpa only [Real.rpow_eq_pow, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hZ1 (show (-5 / 4 : ℝ) ≤ 0 by norm_num)
  have hrat : ‖(family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)) / d‖ ≤ C + 1 := by
    have hh := hlead (t ^ 2) hZR
    have htri := norm_le_norm_sub_add
      ((family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)) / d) 1
    have hh' : ‖(family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)) / d - 1‖ ≤ C :=
      hh.trans (mul_le_of_le_one_right hC.le hp)
    rw [norm_one] at htri
    linarith
  have hnorm : ‖d‖ = ‖piStokesMultiplier‖ * Real.exp (-A * Real.rpow (t ^ 2) (5 / 4)) *
      Real.rpow (t ^ 2) (-1 / 8) := by
    simp only [Real.rpow_eq_pow]
    simp only [d, Real.rpow_eq_pow, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hZ _), neg_mul]
  have hsmall : Real.rpow (t ^ 2) (-1 / 8) ≤ 1 := by
    simpa only [Real.rpow_eq_pow, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hZ1 (show (-1 / 8 : ℝ) ≤ 0 by norm_num)
  have hpower : t ≤ Real.rpow (t ^ 2) (5 / 4) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hZ1 (show (1 : ℝ) ≤ 5 / 4 by norm_num)
    rw [Real.rpow_one] at hh
    simpa only [Real.rpow_eq_pow] using
      (show t ≤ (t ^ 2) ^ (5 / 4 : ℝ) by nlinarith)
  have hexp : Real.exp (-A * Real.rpow (t ^ 2) (5 / 4)) ≤ Real.exp (-A * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith [PainleveNativeActual.action_pos]
  have he : family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ) =
      ((family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)) / d) * d := by
    rw [div_mul_cancel₀ _ hd]
  calc
    _ = ‖(family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)) / d‖ * ‖d‖ := by
      conv_lhs => rw [he, norm_mul]
    _ ≤ (C + 1) * ‖d‖ := mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
    _ ≤ _ := by
      rw [hnorm]
      calc
        _ = ((C + 1) * ‖piStokesMultiplier‖) *
            Real.exp (-A * Real.rpow (t ^ 2) (5 / 4)) * Real.rpow (t ^ 2) (-1 / 8) := by ring
        _ ≤ ((C + 1) * ‖piStokesMultiplier‖) * Real.exp (-A * t) * 1 := by
          gcongr
          exact_mod_cast Real.rpow_nonneg hZ.le (-1 / 8 : ℝ)
        _ = _ := by ring

private def jumpTailData : {p : ℝ × ℝ // 0 < p.1 ∧ 1 < p.2 ∧ ∀ t : ℝ, p.2 ≤ t →
    ‖family 1 ((t ^ 2 : ℝ) : ℂ) - family 0 ((t ^ 2 : ℝ) : ℂ)‖ ≤ p.1 * Real.exp (-A * t)} :=
  Classical.choice (by
    obtain ⟨C, R, hC, hR, hb⟩ := exists_actual_jump_exponential_tail
    exact ⟨⟨(C, R), hC, hR, hb⟩⟩)

def actualContourRadius : ℝ := max contourAnalyticRadius jumpTailData.val.2

lemma actualContourRadius_analytic : contourAnalyticRadius ≤ actualContourRadius := le_max_left _ _
lemma actualContourRadius_gt_one : 1 < actualContourRadius :=
  contourAnalyticRadius_spec.1.trans_le actualContourRadius_analytic

/-- Every polynomial moment of the actual ordered jump is integrable on
the original closed half-line. The radius is fixed before g. -/
theorem actual_coefficient_jump_integrable (ρ : ℝ) (hρ : actualContourRadius ≤ ρ) (g : ℕ) :
    IntegrableOn (coefficientJumpIntegrand g) (Ici ρ) := by
  have hρA := actualContourRadius_analytic.trans hρ
  have hρpos : 0 < ρ := (by linarith [actualContourRadius_gt_one] : 0 < actualContourRadius)
    |>.trans_le hρ
  have hcont : ContinuousOn (coefficientJumpIntegrand g) (Ici ρ) := by
    intro t ht
    have htA := hρA.trans ht
    have ha0 : AnalyticAt ℂ (family 0) ((t ^ 2 : ℝ) : ℂ) := by
      simpa only [ray, Complex.ofReal_zero, mul_zero, exp_zero, mul_one,
        ← Complex.ofReal_pow] using contourAnalyticRadius_spec.2.1 t 0 htA
          ⟨by unfold contourAngle; linarith [Real.pi_pos], le_rfl⟩
    have ha1 := contourAnalyticRadius_spec.2.2 t htA
    have hc : ContinuousAt (fun s : ℝ => family 1 ((s ^ 2 : ℝ) : ℂ) -
        family 0 ((s ^ 2 : ℝ) : ℂ)) t :=
      (ha1.continuousAt.comp (f := fun s : ℝ => ((s ^ 2 : ℝ) : ℂ)) (by fun_prop)).sub
        (ha0.continuousAt.comp (f := fun s : ℝ => ((s ^ 2 : ℝ) : ℂ)) (by fun_prop))
    exact ((by fun_prop : ContinuousAt (fun s : ℝ => ((s ^ (5 * g - 2) : ℝ) : ℂ)) t).mul
      hc).continuousWithinAt
  have hi0 : IntegrableOn (fun t : ℝ => t ^ (5 * g - 2) * Real.exp (-A * t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := ((5 * g - 2 : ℕ) : ℝ)) (p := 1) (b := A)
        (by have h := Nat.cast_nonneg (5 * g - 2) (α := ℝ); linarith)
        (by norm_num) PainleveNativeActual.action_pos
  have hi := (hi0.mono_set (show Ici ρ ⊆ Ioi 0 from fun _ ht => hρpos.trans_le ht)).const_mul
    jumpTailData.val.1
  apply hi.mono' (hcont.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
  have ht0 := hρpos.trans_le ht
  have hb := jumpTailData.property.2.2 t
    ((le_max_right contourAnalyticRadius jumpTailData.val.2).trans (hρ.trans ht))
  rw [coefficientJumpIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg ht0.le _)]
  calc
    _ ≤ t ^ (5 * g - 2) * (jumpTailData.val.1 * Real.exp (-A * t)) := by gcongr
    _ = _ := by ring

lemma actual_jump_integral_tendsto (ρ : ℝ) (hρ : actualContourRadius ≤ ρ) (g : ℕ) :
    Tendsto (fun R : ℝ => ∫ t : ℝ in ρ..R, coefficientJumpIntegrand g t) atTop
      (𝓝 (∫ t : ℝ in Ici ρ, coefficientJumpIntegrand g t)) := by
  have hi := (actual_coefficient_jump_integrable ρ hρ g).mono_set Ioi_subset_Ici_self
  simpa only [integral_Ici_eq_integral_Ioi, id_eq] using
    intervalIntegral_tendsto_integral_Ioi (a := ρ) hi tendsto_id

end WP.Analysis.PainleveContourActual
