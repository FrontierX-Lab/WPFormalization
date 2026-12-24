import Papers.WP.Proof.Analysis.Painleve.CCH.ReciprocalBoundaryPrimitive
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerImaginaryReciprocalBound

/-! Actual original reciprocal period, on the positive imaginary parameter ray.
The logarithmic constant is derived from its fixed line and negative-i arc lift. -/
noncomputable section
namespace WP.Analysis.PainleveReciprocalRenormalization
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativePeriodBasis
open scoped Topology

lemma scalarReciprocal_far_zero_limit :
    Tendsto (fun t : ℝ => ∫ u : ℝ in (-4 : ℝ)..(-1),
      scalarReciprocal ((t : ℂ) * I) u) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u : ℝ in (-4 : ℝ)..(-1), scalarReciprocal 0 u)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := farDominant)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [uIoc_of_le (by norm_num : (-4 : ℝ) ≤ -1)] using
      ((scalarReciprocal_continuous ht).intervalIntegrable
        (μ := volume) (-4) (-1)).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [Measure.ae_ne volume (-3 : ℝ)] with u hz hu
    have hu' : u ∈ Ioc (-4 : ℝ) (-1) := by
      simpa only [uIoc_of_le (by norm_num : (-4 : ℝ) ≤ -1)] using hu
    exact scalarReciprocal_far_bound ⟨hu'.1.le, hu'.2⟩ hz t
  · exact farDominant_integrable
  · filter_upwards [Measure.ae_ne volume (-3 : ℝ)] with u hz hu
    have hu' : u ∈ Ioc (-4 : ℝ) (-1) := by
      simpa only [uIoc_of_le (by norm_num : (-4 : ℝ) ≤ -1)] using hu
    exact (tendsto_const_nhds (x := (1 : ℂ))).div
      (scalarRoot_imaginary_zero_limit u) (scalarRoot_zero_far_ne hu'.2 hz)

lemma arc_reciprocal_zero_limit :
    Tendsto (fun t : ℝ => ∫ p : ℝ in (0 : ℝ)..1,
      lowerArcVelocity (p : ℂ) / lowerArcRoot ((t : ℂ) * I) (p : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ p : ℝ in (0 : ℝ)..1,
          lowerArcVelocity (p : ℂ) / lowerArcRoot 0 (p : ℂ))) := by
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 / 6 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 6)).filter_mono nhdsWithin_le_nhds
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => (5 * Real.pi / 2) * Real.sqrt 6)
  · filter_upwards [self_mem_nhdsWithin, hsmall] with t ht ht'
    have hi := (nativeLowerContourReciprocalPeriod_integrable
      (nativeImaginaryEnergy_mem ht ht')).2.1.aestronglyMeasurable
    simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hi
  · filter_upwards [self_mem_nhdsWithin, hsmall] with t ht ht'
    exact Eventually.of_forall fun p _ => by
      have hr := lowerArc_imaginary_root_lower ht ht' p
      have hrpos := norm_pos_iff.mpr
        (lowerArcRoot_ne_zero (nativeImaginaryEnergy_mem ht ht') p)
      have hspos : 0 < Real.sqrt (6 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      have hprod : 1 ≤ Real.sqrt 6 * ‖lowerArcRoot ((t : ℂ) * I) (p : ℂ)‖ := by
        have hh := (div_le_iff₀ hspos).mp hr
        nlinarith
      rw [norm_div]
      have hv : ‖lowerArcVelocity (p : ℂ)‖ = 5 * Real.pi / 2 := by
        simp only [lowerArcVelocity, norm_mul, norm_neg, norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, lowerArcPhase_real_norm]
        norm_num
        ring
      rw [hv]
      apply (div_le_iff₀ hrpos).mpr
      nlinarith [Real.pi_pos]
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun p _ => by
      have hE : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        have hc : Continuous (fun t : ℝ => (t : ℂ) * I) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hR := (lowerArcRoot_zero_parameter_continuous p).tendsto.comp hE
      have hn : lowerArcRoot 0 (p : ℂ) ≠ 0 := by
        rw [lowerArcRoot_zero_eq_reference]
        exact lowerArcReferenceRoot_ne_zero p
      exact tendsto_const_nhds.div hR hn

lemma original_reciprocal_scalar_coordinates (s : ℂ) :
    nativeLowerContourReciprocalPeriod s =
      (∫ u : ℝ in (-4 : ℝ)..1, scalarReciprocal s u) +
        (∫ p : ℝ in (0 : ℝ)..1,
          lowerArcVelocity (p : ℂ) / lowerArcRoot s (p : ℂ)) := by
  unfold nativeLowerContourReciprocalPeriod
  congr 1
  have hcoord (p : ℝ) : scalarRoot s (5 * p - 4) = lowerLineRoot s (p : ℂ) := by
    rw [scalarRoot_eq_lineRoot]
    congr 1
    push_cast
    ring
  have hf : (fun p : ℝ => lowerLineVelocity (p : ℂ) / lowerLineRoot s (p : ℂ)) =
      fun p : ℝ => (5 : ℝ) • scalarReciprocal s (5 * p + -4) := by
    funext p
    rw [← hcoord]
    simp only [lowerLineVelocity, scalarReciprocal, Complex.real_smul, sub_eq_add_neg,
      Complex.ofReal_ofNat]
    ring
  rw [hf, intervalIntegral.integral_smul]
  have hh := intervalIntegral.smul_integral_comp_mul_add
    (f := scalarReciprocal s) (a := (0 : ℝ)) (b := 1) 5 (-4)
  convert hh using 1
  norm_num

lemma original_reciprocal_model_decomposition {t : ℝ} (ht : 0 < t) :
    nativeLowerContourReciprocalPeriod ((t : ℂ) * I) - log ((t : ℂ) * I) =
      (∫ u : ℝ in (-4 : ℝ)..(-1), scalarReciprocal ((t : ℂ) * I) u) +
      (∫ u : ℝ in (-1 : ℝ)..1, cubicCorrection t u) +
      (quadraticIntegral t - log ((t : ℂ) * I)) +
      (∫ p : ℝ in (0 : ℝ)..1,
        lowerArcVelocity (p : ℂ) / lowerArcRoot ((t : ℂ) * I) (p : ℂ)) := by
  rw [original_reciprocal_scalar_coordinates]
  have hf := (scalarReciprocal_continuous ht).intervalIntegrable (μ := volume) (-4) (-1)
  have hg := (scalarReciprocal_continuous ht).intervalIntegrable (μ := volume) (-1) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hf hg]
  have hc := (cubicCorrection_continuous ht).intervalIntegrable (μ := volume) (-1) 1
  have hq := (quadraticReciprocal_continuous ht).intervalIntegrable (μ := volume) (-1) 1
  have he : (∫ u : ℝ in (-1 : ℝ)..1, scalarReciprocal ((t : ℂ) * I) u) =
      (∫ u : ℝ in (-1 : ℝ)..1, cubicCorrection t u) + quadraticIntegral t := by
    unfold quadraticIntegral
    rw [← intervalIntegral.integral_add hc hq]
    congr 1
    funext u
    simp [cubicCorrection]
  rw [he]
  ring

lemma positive_inverse_logs {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x * y = 1) :
    log (x : ℂ) = -log (y : ℂ) := by
  have hh := Real.log_mul hx.ne' hy.ne'
  rw [hxy, Real.log_one] at hh
  have he : Real.log x = -Real.log y := by linarith
  rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le]
  exact_mod_cast he

lemma aux_root_endpoint_values :
    lowerRealAuxRoot (-1) = (Real.sqrt 2 : ℂ) ∧
      lowerRealAuxRoot 0 = reciprocalScale ∧ lowerRealAuxRoot 1 = 2 ∧
        lowerRealAuxRoot (-4) = I := by
  have hs (a : ℝ) (ha : 0 ≤ a) : sqrt (a : ℂ) = (Real.sqrt a : ℂ) :=
    Complex.sqrt_of_nonneg (by exact_mod_cast ha)
  constructor
  · convert hs 2 (by norm_num) using 1
    unfold lowerRealAuxRoot
    congr 1
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · convert hs 3 (by norm_num) using 1
    · norm_num [lowerRealAuxRoot]
    · rfl
  · convert hs 4 (by norm_num) using 1 <;> norm_num [lowerRealAuxRoot]
  · norm_num [lowerRealAuxRoot, Complex.sqrt_neg_one]

lemma scale_real_complement_logs :
    log (reciprocalScale - (Real.sqrt 2 : ℂ)) =
      -log (reciprocalScale + (Real.sqrt 2 : ℂ)) ∧
    log (2 - reciprocalScale) = -log (2 + reciprocalScale) := by
  have ha := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have hb := Real.sqrt_nonneg (2 : ℝ)
  have hba : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hab : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hA := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hB := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · have hh := positive_inverse_logs (x := Real.sqrt 3 - Real.sqrt 2)
      (y := Real.sqrt 3 + Real.sqrt 2) (by linarith) (by linarith)
      (by nlinarith)
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, reciprocalScale] using hh
  · have hh := positive_inverse_logs (x := 2 - Real.sqrt 3) (y := 2 + Real.sqrt 3)
      (by linarith) (by linarith) (by nlinarith)
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat,
      reciprocalScale] using hh

/-- The actual opposite endpoint arguments differ by pi; the lower sheet is essential. -/
lemma scale_endpoint_log_jump :
    log (reciprocalScale + I) - log (-reciprocalScale - I) = (Real.pi : ℂ) * I := by
  have him : 0 < (reciprocalScale + I).im := by norm_num [reciprocalScale]
  have hh := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
  have he : -reciprocalScale - I = -(reciprocalScale + I) := by ring
  rw [he, Complex.log, Complex.log, norm_neg, hh]
  push_cast
  ring

lemma remaining_real_log_constant :
    -4 * log (reciprocalScale + reciprocalScale) - 2 * (Real.log 2 : ℂ) =
      ((-2 * Real.log 24 : ℝ) : ℂ) := by
  have ha := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have hE : reciprocalScale + reciprocalScale = ((2 * Real.sqrt 3 : ℝ) : ℂ) := by
    simp [reciprocalScale]
    ring
  rw [hE, ← Complex.ofReal_log (by positivity)]
  have hh : -4 * Real.log (2 * Real.sqrt 3) - 2 * Real.log 2 = -2 * Real.log 24 := by
    have hL := Real.log_pow (2 * Real.sqrt 3) 2
    have hpow : (2 * Real.sqrt 3) ^ 2 = 12 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [hpow] at hL
    norm_num only [Nat.cast_ofNat] at hL
    have hM := Real.log_mul (by norm_num : (12 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num only [show (12 : ℝ) * 2 = 24 by norm_num] at hM
    linarith
  exact_mod_cast hh

lemma actual_boundary_log_constant :
    (farLogPrimitive (-1) - farLogPrimitive (-4)) +
      (centralLogPrimitive 1 + centralLogPrimitive (-1) - 2 * centralLogPrimitive 0) +
      (-2 : ℂ) * (Real.log 2 : ℂ) + (arcLogPrimitive 1 - arcLogPrimitive 0) =
        ((-2 * Real.log 24 : ℝ) : ℂ) + (Real.pi : ℂ) * I := by
  rcases aux_root_endpoint_values with ⟨hm, hz, hp, hb⟩
  rcases scale_real_complement_logs with ⟨hminus, htwo⟩
  have he : -I + reciprocalScale = reciprocalScale - I := by ring
  have he' : -I - reciprocalScale = -reciprocalScale - I := by ring
  have hp' : log (reciprocalScale + 2) = log (2 + reciprocalScale) := by congr 1; ring
  simp only [farLogPrimitive, centralLogPrimitive, arcLogPrimitive, hm, hz, hp, hb,
    Complex.ofReal_zero, Complex.ofReal_one, lowerArcAuxRoot_one, lowerArcAuxRoot_zero,
    he, he', hp', hminus, htwo]
  linear_combination scale_endpoint_log_jump + remaining_real_log_constant

/-- The fixed original reciprocal period has the true renormalized boundary constant. -/
theorem actual_reciprocal_renormalized_limit :
    Tendsto (fun t : ℝ => nativeLowerContourReciprocalPeriod ((t : ℂ) * I) -
      log ((t : ℂ) * I)) (𝓝[>] (0 : ℝ))
        (𝓝 (((-2 * Real.log 24 : ℝ) : ℂ) + (Real.pi : ℂ) * I)) := by
  have hh := ((scalarReciprocal_far_zero_limit.add cubicCorrection_integral_zero_limit).add
    quadratic_renormalized_limit).add arc_reciprocal_zero_limit
  rw [far_zero_integral_primitive, cubicCorrection_zero_integral_primitive,
    arc_zero_integral_primitive, actual_boundary_log_constant] at hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact hh.congr' (hpos.mono fun t ht => (original_reciprocal_model_decomposition ht).symm)

/-- Using a real logarithm changes the imaginary constant by the actual arg(it)=pi/2. -/
theorem actual_reciprocal_real_log_renormalized_limit :
    Tendsto (fun t : ℝ => nativeLowerContourReciprocalPeriod ((t : ℂ) * I) -
      (Real.log t : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (((-2 * Real.log 24 : ℝ) : ℂ) + (3 * Real.pi / 2 : ℂ) * I)) := by
  have hh := actual_reciprocal_renormalized_limit.add
    (tendsto_const_nhds (x := (Real.pi : ℂ) / 2 * I))
  have he : (((-2 * Real.log 24 : ℝ) : ℂ) + (Real.pi : ℂ) * I) +
      (Real.pi : ℂ) / 2 * I =
        ((-2 * Real.log 24 : ℝ) : ℂ) + (3 * Real.pi / 2 : ℂ) * I := by ring
  rw [he] at hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact hh.congr' (hpos.mono fun t ht => by
    rw [imaginary_energy_log ht]
    ring)

end WP.Analysis.PainleveReciprocalRenormalization

