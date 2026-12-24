import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.ComplexPhysicalOuterMinimum
import Papers.WP.Proof.Geometry.ActualNeumannFiniteFourier.FiniteLinearExtension

/-! Actual coefficients of the SAME original outer function supply the
finite inward trial and its energy bound. No low-energy coefficient family,
inverse-coordinate profile, or extension estimate is supplied as a field. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

theorem original_radial_slice_deriv (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v) (r theta : ℝ) :
    deriv (fun x => v (x, theta)) r = fderiv ℝ v (r, theta) (1, 0) := by
  have hp : HasDerivAt (fun x : ℝ => (x, theta)) (1, 0) r := by
    simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r theta)
  exact (((hv.differentiable (by norm_num)) (r, theta)).hasFDerivAt.comp_hasDerivAt r hp).deriv

theorem original_angular_slice_deriv (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v) (r theta : ℝ) :
    deriv (fun x => v (r, x)) theta = fderiv ℝ v (r, theta) (0, 1) := by
  have hp : HasDerivAt (fun x : ℝ => (r, x)) (0, 1) theta := by
    simpa using (hasDerivAt_const theta r).prodMk (hasDerivAt_id theta)
  exact (((hv.differentiable (by norm_num)) (r, theta)).hasFDerivAt.comp_hasDerivAt theta hp).deriv

theorem original_coefficients_physical_energy (ell R : ℝ) (hell : 0 < ell)
    (s : Finset ℤ) (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    ∑ k ∈ s, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) R (R + 1)
      (actualRadialCoefficient v k) ≤ physicalCylinderEnergy ell R (R + 1) v := by
  let D : ℝ × ℝ → ℝ := fun p => ell * Real.cosh p.1 *
    ‖fderiv ℝ v p (1, 0)‖ ^ 2 + (ell * Real.cosh p.1)⁻¹ * ‖fderiv ℝ v p (0, 1)‖ ^ 2
  have hVr : Continuous (fun p : ℝ × ℝ => fderiv ℝ v p (1, 0)) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hVt : Continuous (fun p : ℝ × ℝ => fderiv ℝ v p (0, 1)) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD : Continuous D :=
    (((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).mul (hVr.norm.pow 2)).add
      (((continuous_conformal_density ell hell.ne').comp continuous_fst).mul (hVt.norm.pow 2)))
  have hI : Continuous (fun r : ℝ => ∫ theta in (0 : ℝ)..1, D (r, theta)) := by
    have hh := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Icc (0 : ℝ) 1) (f := fun r theta => D (r, theta)) hD isCompact_Icc
    simpa only [integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le zero_le_one] using hh
  have hE : physicalCylinderEnergy ell R (R + 1) v =
      ∫ r in R..R + 1, ∫ theta in (0 : ℝ)..1, D (r, theta) := by
    unfold physicalCylinderEnergy
    apply intervalIntegral.integral_congr
    intro r _
    apply intervalIntegral.integral_congr
    intro theta _
    dsimp only
    rw [original_radial_slice_deriv v hv, original_angular_slice_deriv v hv]
  have hg (k : ℤ) := contDiff_actualRadialCoefficient v hv k
  have hEach (k : ℤ) : Continuous (fun r => ell * Real.cosh r *
      ‖deriv (actualRadialCoefficient v k) r‖ ^ 2 +
      (ell * Real.cosh r)⁻¹ * (2 * Real.pi * |(k : ℝ)|) ^ 2 *
        ‖actualRadialCoefficient v k r‖ ^ 2) :=
    (((continuous_const.mul Real.continuous_cosh).mul
      (((hg k).continuous_deriv le_rfl).norm.pow 2)).add
      (((continuous_conformal_density ell hell.ne').mul continuous_const).mul
        ((hg k).continuous.norm.pow 2)))
  have hpoint (r : ℝ) : (∑ k ∈ s, (ell * Real.cosh r *
      ‖deriv (actualRadialCoefficient v k) r‖ ^ 2 +
      (ell * Real.cosh r)⁻¹ * (2 * Real.pi * |(k : ℝ)|) ^ 2 *
        ‖actualRadialCoefficient v k r‖ ^ 2)) ≤ ∫ theta in (0 : ℝ)..1, D (r, theta) := by
    have hr := actualRadialCoefficients_radial_energy s v hv r
    have ht := actualCircleCoefficients_angular_energy s (fun theta => v (r, theta))
      (hv.comp (contDiff_const.prodMk contDiff_id)) (hperiod r)
    simp_rw [original_angular_slice_deriv v hv] at ht
    have hradint : IntervalIntegrable
        (fun theta => ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2) volume 0 1 :=
      ((hVr.comp (continuous_const.prodMk continuous_id)).norm.pow 2).intervalIntegrable 0 1
    have hangint : IntervalIntegrable
        (fun theta => ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) volume 0 1 :=
      ((hVt.comp (continuous_const.prodMk continuous_id)).norm.pow 2).intervalIntegrable 0 1
    dsimp only [D]
    rw [intervalIntegral.integral_add (hradint.const_mul _) (hangint.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hb := add_le_add
      (mul_le_mul_of_nonneg_left hr (mul_pos hell (Real.cosh_pos r)).le)
      (mul_le_mul_of_nonneg_left ht (inv_pos.mpr (mul_pos hell (Real.cosh_pos r))).le)
    simpa only [actualRadialCoefficient, Finset.mul_sum, Finset.sum_add_distrib,
      mul_assoc] using hb
  have hswap : (∑ k ∈ s, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) R (R + 1)
      (actualRadialCoefficient v k)) = ∫ r in R..R + 1,
      ∑ k ∈ s, (ell * Real.cosh r * ‖deriv (actualRadialCoefficient v k) r‖ ^ 2 +
        (ell * Real.cosh r)⁻¹ * (2 * Real.pi * |(k : ℝ)|) ^ 2 *
          ‖actualRadialCoefficient v k r‖ ^ 2) := by
    unfold physicalModeEnergy
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hEach k).intervalIntegrable R (R + 1))]
  rw [hswap, hE]
  exact intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    ((continuous_finsetSum s (fun k _ => hEach k)).intervalIntegrable R (R + 1))
    (hI.intervalIntegrable R (R + 1)) (fun r _ => hpoint r)

/-- A genuine finite complex-linear inward trial from the literal Fourier
trace of the original outer function, bounded by that ORIGINAL function's
physical energy. No formal coefficient-energy hypothesis is present. -/
theorem original_outer_finite_extension_bound (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (s : Finset ℤ) (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    actualModeJacobianEnergy ell 0 R
      (finiteInwardExtension ell R s (fun k => actualRadialCoefficient v k R)) ≤
      2 * physicalCylinderEnergy ell R (R + 1) v := by
  change actualModeJacobianEnergy ell 0 R
    (actualFiniteModesPlane ell s
      (inwardFourierProfiles ell R (fun k => actualRadialCoefficient v k R))) ≤ _
  rw [actualFiniteModesPlane_energy ell 0 R hell.ne' s _
    (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' _ k)]
  calc
    _ ≤ 2 * ∑ k ∈ s, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) R (R + 1)
        (actualRadialCoefficient v k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      exact original_physical_mode_transfer ell R hell hR hsmall k _
        (contDiff_actualRadialCoefficient v hv k)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (original_coefficients_physical_energy ell R hell s v hv hperiod) (by norm_num)

theorem original_contDiff_fermiPlane (ell : ℝ) : ContDiff ℝ 1 (fermiPlane ell) := by
  change ContDiff ℝ 1 (fun p : ℝ × ℝ =>
    (Real.exp (ell * p.2) * Real.sinh p.1 / Real.cosh p.1,
      Real.exp (ell * p.2) / Real.cosh p.1))
  have he : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.exp (ell * p.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.sinh p.1) :=
    Real.contDiff_sinh.comp contDiff_fst
  have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.cosh p.1) :=
    Real.contDiff_cosh.comp contDiff_fst
  have hn (p : ℝ × ℝ) : Real.cosh p.1 ≠ 0 := ne_of_gt (Real.cosh_pos p.1)
  exact ((he.mul hs).div hc hn).prodMk (he.div hc hn)

/-- SAME original H² function and its actual differential energy on the
outer strip supply the inward finite trial. The only input periodicity is
the actual physical boundary identification, not a comparison estimate. -/
theorem original_H2_outer_finite_extension_bound (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (s : Finset ℤ) (f : ℝ × ℝ → ℂ) (hf : ContDiffOn ℝ 1 f {p | 0 < p.2})
    (hperiod : ∀ r : ℝ, f (fermiPlane ell (r, 1)) = f (fermiPlane ell (r, 0))) :
    actualModeJacobianEnergy ell 0 R
      (finiteInwardExtension ell R s
        (fun k => actualRadialCoefficient (fun p => f (fermiPlane ell p)) k R)) ≤
      2 * actualModeJacobianEnergy ell R (R + 1) f := by
  have hvOn : ContDiffOn ℝ 1 (fun p => f (fermiPlane ell p)) univ :=
    hf.comp (original_contDiff_fermiPlane ell).contDiffOn
      (fun p _ => (fermiPoint p.1 (ell * p.2)).im_pos)
  have hv : ContDiff ℝ 1 (fun p => f (fermiPlane ell p)) := contDiffOn_univ.mp hvOn
  rw [actualModeJacobianEnergy_eq_physical ell R (R + 1) hell.ne' f hf]
  exact original_outer_finite_extension_bound ell R hell hR hsmall s _ hv hperiod

/-- The full original boundary-coefficient square series is summable,
with no finite-mode cutoff or supplied summability premise. -/
theorem original_trace_coefficients_square_summable (v : ℝ × ℝ → ℂ)
    (hv : ContDiff ℝ 1 v) (R : ℝ) :
    Summable (fun k : ℤ => ‖actualRadialCoefficient v k R‖ ^ 2) := by
  apply summable_of_sum_le (c := ∫ theta in (0 : ℝ)..1, ‖v (R, theta)‖ ^ 2)
    (fun k => sq_nonneg _)
  intro s
  exact actualCircleCoefficients_bessel s (fun theta => v (R, theta))
    (hv.continuous.comp (continuous_const.prodMk continuous_id))

/-- The full actual inward-mode energy series is genuinely summable and
bounded by the SAME original outer energy. This supplies vanishing energy
tails for the H1 completion step, rather than assuming that step's input. -/
theorem original_inward_energy_series (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (hperiod : ∀ r : ℝ, v (r, 1) = v (r, 0)) :
    Summable (fun k : ℤ => physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (inwardFourierProfiles ell R (fun j => actualRadialCoefficient v j R) k)) ∧
    (∑' k : ℤ, physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
      (inwardFourierProfiles ell R (fun j => actualRadialCoefficient v j R) k)) ≤
        2 * physicalCylinderEnergy ell R (R + 1) v := by
  let E : ℤ → ℝ := fun k => physicalModeEnergy ell (2 * Real.pi * |(k : ℝ)|) 0 R
    (inwardFourierProfiles ell R (fun j => actualRadialCoefficient v j R) k)
  have hnonneg : 0 ≤ E := by
    intro k
    dsimp only [E, physicalModeEnergy]
    apply intervalIntegral.integral_nonneg hR
    intro r _
    positivity
  have hbound (s : Finset ℤ) : ∑ k ∈ s, E k ≤
      2 * physicalCylinderEnergy ell R (R + 1) v := by
    have hb := original_outer_finite_extension_bound ell R hell hR hsmall s v hv hperiod
    change actualModeJacobianEnergy ell 0 R
      (actualFiniteModesPlane ell s
        (inwardFourierProfiles ell R (fun k => actualRadialCoefficient v k R))) ≤ _ at hb
    rw [actualFiniteModesPlane_energy ell 0 R hell.ne' s _
      (fun k _ => contDiff_inwardFourierProfiles ell R hell.ne' _ k)] at hb
    exact hb
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

end WP.V5.Stage1.FermiCollar
