import Papers.WP.Proof.Analysis.Painleve.CCH.NativeCircleZeroSheets

/-! An actual primitive on the auxiliary lift evaluates the independent
circle's zero-energy period. No paper-cycle identification is used. -/
noncomputable section
namespace WP.Analysis.PainleveNativeCircle
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

lemma circleZeroAuxRoot_real_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleZeroAuxRoot (x : ℂ))
      (circleVelocity (t : ℂ) / (2 * circleZeroAuxRoot (t : ℂ))) t := by
  have hv := (circleZeroAuxRoot_real_analytic t).differentiableAt.hasDerivAt.comp_ofReal
  have hs := hv.pow 2
  have hu := ((circleCoordinate_hasDerivAt (t : ℂ)).comp_ofReal).add_const 3
  have he : HasDerivAt (fun x : ℝ => circleZeroAuxRoot (x : ℂ) ^ 2)
      (circleVelocity (t : ℂ)) t := by
    simpa only [circleZeroAuxRoot_square] using hu
  have hd := hs.unique he
  apply hv.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (circleZeroAuxRoot_ne_zero t))).mpr
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, mul_comm, mul_left_comm] using hd

def circleZeroPrimitive (t : ℝ) : ℂ :=
  (2 / (5 * ((Real.sqrt 3 : ℝ) : ℂ))) *
    (circleCoordinate (t : ℂ) - 2) * circleZeroAuxRoot (t : ℂ) ^ 3

lemma circleZeroPrimitive_continuous : Continuous circleZeroPrimitive := by
  unfold circleZeroPrimitive
  exact (continuous_const.mul (circleCoordinate_real_continuous.sub continuous_const)).mul
    (circleZeroAuxRoot_real_continuous.pow 3)

lemma circleZeroPrimitive_hasDerivAt (t : ℝ) :
    HasDerivAt circleZeroPrimitive
      (circleZeroRootCandidate t * circleVelocity (t : ℂ)) t := by
  have hc : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  have hv := circleZeroAuxRoot_real_hasDerivAt t
  have hp := (((circleCoordinate_hasDerivAt (t : ℂ)).comp_ofReal.sub_const 2).mul
    (hv.pow 3)).const_mul (2 / (5 * ((Real.sqrt 3 : ℝ) : ℂ)))
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.reduceSub] at hp
  convert hp using 1
  · funext x
    dsimp only [circleZeroPrimitive, Pi.mul_apply, Pi.pow_apply]
    ring
  · dsimp only [circleZeroRootCandidate]
    symm
    calc
      _ = (circleVelocity (t : ℂ) * circleZeroAuxRoot (t : ℂ) /
          (5 * ((Real.sqrt 3 : ℝ) : ℂ))) *
          (2 * circleZeroAuxRoot (t : ℂ) ^ 2 + 3 * circleCoordinate (t : ℂ) - 6) := by
        field_simp [circleZeroAuxRoot_ne_zero t, hc]
        ring
      _ = _ := by
        rw [circleZeroAuxRoot_square]
        field_simp
        ring

lemma circleZeroAuxRoot_half : circleZeroAuxRoot (1 / 2 : ℂ) =
    ((Real.sqrt 3 : ℝ) : ℂ) := by
  have hp : circlePhase (-(1 / 2 : ℂ)) = -1 := by
    unfold circlePhase
    rw [show (2 * (Real.pi : ℂ) * I) * (-(1 / 2 : ℂ)) =
      -((Real.pi : ℂ) * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hs : sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
    simpa using Complex.sqrt_of_nonneg (a := ((3 : ℝ) : ℂ)) (by
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 3))
  unfold circleZeroAuxRoot circleZeroAuxRadicand
  rw [show ((Real.pi : ℂ) * I) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 * I by ring,
    Complex.exp_pi_div_two_mul_I]
  rw [hp]
  norm_num [hs]

lemma circleZeroPrimitive_half : circleZeroPrimitive (1 / 2) = (-12 / 5 : ℂ) := by
  have hc : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  norm_num only [circleZeroPrimitive, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, circleCoordinate_half, circleZeroAuxRoot_half]
  rw [pow_succ, hs]
  field_simp
  ring

lemma circleZeroPrimitive_endpoints : circleZeroPrimitive 0 + circleZeroPrimitive 1 = 0 := by
  simp only [circleZeroPrimitive, Complex.ofReal_zero, Complex.ofReal_one,
    circleCoordinate_zero, circleCoordinate_one, circleZeroAuxRoot_zero,
    circleZeroAuxRoot_one]
  ring

lemma circleLiftRoot_zero_half : circleLiftRoot 0 (1 / 2 : ℂ) = 0 := by
  have hh := circleLiftRoot_square 0 (1 / 2)
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    circleCoordinate_half, nativeCubic, zero_pow (by norm_num : (3 : ℕ) ≠ 0),
    zero_div, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hh
  exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hh

/-- This independent cycle has the positive constant, unlike the paper's J. -/
theorem nativeCirclePeriod_zero_value : nativeCirclePeriod 0 = (24 / 5 : ℂ) := by
  let f : ℝ → ℂ := fun t => circleLiftRoot 0 (t : ℂ) * circleVelocity (t : ℂ)
  let g : ℝ → ℂ := fun t => circleZeroRootCandidate t * circleVelocity (t : ℂ)
  have hf : Continuous f := circleLiftRoot_zero_real_continuous.mul
    circleVelocity_real_continuous
  have hg : Continuous g := circleZeroRootCandidate_continuous.mul
    circleVelocity_real_continuous
  have hleft : (∫ t in (0 : ℝ)..(1 / 2), f t) = -(∫ t in (0 : ℝ)..(1 / 2), g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    by_cases hh : t = 1 / 2
    · subst t
      norm_num [f, g, circleLiftRoot_zero_half, circleZeroRootCandidate,
        circleCoordinate_half]
    · dsimp only [f, g]
      rw [circleLiftRoot_zero_first_half ⟨ht.1, lt_of_le_of_ne ht.2 hh⟩]
      ring
  have hright : (∫ t in (1 / 2 : ℝ)..1, f t) = ∫ t in (1 / 2 : ℝ)..1, g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    by_cases hh : t = 1 / 2
    · subst t
      norm_num [f, g, circleLiftRoot_zero_half, circleZeroRootCandidate,
        circleCoordinate_half]
    · dsimp only [f, g]
      rw [circleLiftRoot_zero_second_half ⟨lt_of_le_of_ne ht.1 (Ne.symm hh), ht.2⟩]
  have hp0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ht : t ∈ uIcc (0 : ℝ) (1 / 2)) => circleZeroPrimitive_hasDerivAt t)
    (hg.intervalIntegrable 0 (1 / 2))
  have hp1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ht : t ∈ uIcc (1 / 2 : ℝ) 1) => circleZeroPrimitive_hasDerivAt t)
    (hg.intervalIntegrable (1 / 2) 1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 (1 / 2)) (hf.intervalIntegrable (1 / 2) 1)
  change (∫ t in (0 : ℝ)..1, f t) = _
  rw [circleZeroPrimitive_half] at hp0 hp1
  linear_combination -hsplit + hleft + hright - hp0 + hp1 + circleZeroPrimitive_endpoints

/-- Entire actual parameter-domain limit, not an assumed asymptotic value. -/
theorem nativeCirclePeriod_zero_limit_value :
    Tendsto nativeCirclePeriod (𝓝[circleParameterDomain] (0 : ℂ)) (𝓝 (24 / 5 : ℂ)) := by
  have hh := nativeCirclePeriod_zero_limit
  change Tendsto nativeCirclePeriod (𝓝[circleParameterDomain] (0 : ℂ))
    (𝓝 (nativeCirclePeriod 0)) at hh
  rwa [nativeCirclePeriod_zero_value] at hh

theorem nativeCirclePeriod_negative_real_zero_limit_value :
    Tendsto (fun x : ℝ => nativeCirclePeriod (x : ℂ)) (𝓝[<] (0 : ℝ))
      (𝓝 (24 / 5 : ℂ)) :=
  nativeCirclePeriod_zero_limit_value.comp circle_real_energy_tendsto_zero

end WP.Analysis.PainleveNativeCircle
