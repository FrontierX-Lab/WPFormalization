import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourZeroValue
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourPicardFuchs

/-! Actual du/r bounds on the positive imaginary energy ray. Both root lower
bounds follow from the actual cubic and its same original square roots. -/
noncomputable section
namespace WP.Analysis.PainleveNativePeriodBasis
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open scoped Topology

lemma nativeImaginaryEnergy_mem {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 6) :
    (t : ℂ) * I ∈ lowerContourDomain := by
  change 0 < ((t : ℂ) * I).im ∧ ‖(t : ℂ) * I‖ < 1 / 6
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, norm_mul, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using And.intro ht ht'

lemma lowerLine_imaginary_root_lower {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.sqrt t ≤ ‖lowerLineRoot ((t : ℂ) * I) (x : ℂ)‖ := by
  have hp : (nativeCubic (lowerLineCoordinate (x : ℂ)) ((t : ℂ) * I)).im = t := by
    rw [lowerLine_cubic_im]
    simp
  have hn := Complex.abs_im_le_norm
    (nativeCubic (lowerLineCoordinate (x : ℂ)) ((t : ℂ) * I))
  rw [hp, abs_of_pos ht] at hn
  have hs := congrArg (fun z : ℂ => ‖z‖) (lowerLineRoot_square ((t : ℂ) * I) x)
  rw [norm_pow] at hs
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hn.trans_eq hs.symm⟩

lemma lowerArc_imaginary_root_lower {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 6) (x : ℝ) :
    1 / Real.sqrt 6 ≤ ‖lowerArcRoot ((t : ℂ) * I) (x : ℂ)‖ := by
  have hn : ‖(t : ℂ) * I‖ = t := by simp [abs_of_pos ht]
  have hp : (1 / 6 : ℝ) ≤ ‖nativeCubic (lowerArcCoordinate (x : ℂ)) ((t : ℂ) * I)‖ := by
    have he : nativeCubic (lowerArcCoordinate (x : ℂ)) 0 =
        nativeCubic (lowerArcCoordinate (x : ℂ)) ((t : ℂ) * I) - (t : ℂ) * I := by
      unfold nativeCubic
      ring
    have hh := norm_sub_le (nativeCubic (lowerArcCoordinate (x : ℂ)) ((t : ℂ) * I))
      ((t : ℂ) * I)
    rw [← he, hn] at hh
    linarith [lowerArc_cubic_zero_norm_lower x]
  have hs := congrArg (fun z : ℂ => ‖z‖) (lowerArcRoot_square ((t : ℂ) * I) x)
  rw [norm_pow] at hs
  have hr : Real.sqrt (1 / 6 : ℝ) ≤ ‖lowerArcRoot ((t : ℂ) * I) (x : ℂ)‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hp.trans_eq hs.symm⟩
  simpa only [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] using hr

/-- The true line and arc integrals have the original path-length constants. -/
theorem nativeLowerContourReciprocalPeriod_imaginary_bound {t : ℝ}
    (ht : 0 < t) (ht' : t < 1 / 6) :
    ‖nativeLowerContourReciprocalPeriod ((t : ℂ) * I)‖ ≤
      5 / Real.sqrt t + (5 * Real.pi / 2) * Real.sqrt 6 := by
  have hmem := nativeImaginaryEnergy_mem ht ht'
  have hl : ‖∫ x : ℝ in (0 : ℝ)..1,
      lowerLineVelocity (x : ℂ) / lowerLineRoot ((t : ℂ) * I) (x : ℂ)‖ ≤
        5 / Real.sqrt t := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 5 / Real.sqrt t)
      (f := fun x : ℝ => lowerLineVelocity (x : ℂ) /
        lowerLineRoot ((t : ℂ) * I) (x : ℂ)) (fun x _ => by
        rw [norm_div]
        norm_num only [lowerLineVelocity, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ht)
          (lowerLine_imaginary_root_lower ht x))
    simpa using hh
  have ha : ‖∫ x : ℝ in (0 : ℝ)..1,
      lowerArcVelocity (x : ℂ) / lowerArcRoot ((t : ℂ) * I) (x : ℂ)‖ ≤
        (5 * Real.pi / 2) * Real.sqrt 6 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := (5 * Real.pi / 2) * Real.sqrt 6)
      (f := fun x : ℝ => lowerArcVelocity (x : ℂ) /
        lowerArcRoot ((t : ℂ) * I) (x : ℂ)) (fun x _ => by
        have hr := lowerArc_imaginary_root_lower ht ht' x
        have hrpos := norm_pos_iff.mpr (lowerArcRoot_ne_zero hmem x)
        have hspos : 0 < Real.sqrt (6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
        have hprod : 1 ≤ Real.sqrt 6 * ‖lowerArcRoot ((t : ℂ) * I) (x : ℂ)‖ := by
          have hh := (div_le_iff₀ hspos).mp hr
          nlinarith
        rw [norm_div]
        have hv : ‖lowerArcVelocity (x : ℂ)‖ = 5 * Real.pi / 2 := by
          simp only [lowerArcVelocity, norm_mul, norm_neg, norm_I, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos, lowerArcPhase_real_norm]
          norm_num
          ring
        rw [hv]
        apply (div_le_iff₀ hrpos).mpr
        nlinarith [Real.pi_pos])
    simpa using hh
  exact (norm_add_le _ _).trans (add_le_add hl ha)

theorem nativeLowerContourPeriod_deriv_imaginary_bound {t : ℝ}
    (ht : 0 < t) (ht' : t < 1 / 6) :
    ‖deriv nativeLowerContourPeriod ((t : ℂ) * I)‖ ≤
      (5 / Real.sqrt t + (5 * Real.pi / 2) * Real.sqrt 6) / 2 := by
  rw [nativeLowerContourPeriod_deriv (nativeImaginaryEnergy_mem ht ht'), norm_div]
  norm_num only [Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (nativeLowerContourReciprocalPeriod_imaginary_bound ht ht')
    (by norm_num)

end WP.Analysis.PainleveNativePeriodBasis
