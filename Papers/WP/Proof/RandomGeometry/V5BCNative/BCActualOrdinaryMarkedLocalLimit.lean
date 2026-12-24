import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedLocalKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCIntegerPairBridgeFourierScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Fourier local limit for the original angular tree's joint traversal
length and physical red-leaf count. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common WP.V5.Brownian.BC.Geometry

private def markedFourierIntegrand (n leaves : ℕ) (θ : ℝ × ℝ) : ℂ :=
  (actualBCMarkedOffspringCharacteristic θ)^n * integerPairBridgePhase (1, -(leaves : ℤ)) θ

private theorem measurable_markedFourierIntegrand (n leaves : ℕ) :
    Measurable (markedFourierIntegrand n leaves) := by
  have hPhase : Measurable (integerPairBridgePhase (1, -(leaves : ℤ))) := by
    unfold integerPairBridgePhase integerBridgePhase
    fun_prop
  exact (actualBCMarkedOffspring_characteristic_continuous.measurable.pow_const n).mul hPhase

private theorem markedFourierIntegrand_centered (n leaves : ℕ) (θ : ℝ × ℝ) :
    markedFourierIntegrand n leaves θ = (actualBCMarkedCenteredCharacteristic θ)^n *
      Complex.exp (((θ.1 - ordinaryMarkedLeafResidual n leaves * θ.2 : ℝ) : ℂ) * Complex.I) := by
  simp only [markedFourierIntegrand, actualBCMarkedCenteredCharacteristic,
    integerPairBridgePhase, integerBridgePhase, Int.cast_one, one_mul]
  rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc (actualBCMarkedOffspringCharacteristic θ ^ n),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  unfold ordinaryMarkedLeafResidual
  push_cast
  ring

private theorem rescaledLocalIntegral_eq_markedFourier (n leaves : ℕ) (hn : 0 < n) :
    (∫ u, ordinaryMarkedRescaledLocalKernel n leaves u
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) =
      (n : ℝ) • ∫ θ in ordinaryMarkedLocalBox 1, markedFourierIntegrand n leaves θ
        ∂(integerBridgeFourierWindow.prod integerBridgeFourierWindow) := by
  let a := Real.sqrt (n : ℝ)
  let f := (ordinaryMarkedLocalBox 1).indicator (markedFourierIntegrand n leaves)
  let J := Ioc (-Real.pi * a) (Real.pi * a)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hf : Measurable f := (measurable_markedFourierIntegrand n leaves).indicator
    (measurableSet_ordinaryMarkedLocalBox 1)
  have hSame (u : ℝ × ℝ) : (u.1 * a⁻¹, u.2 * a⁻¹) ∈ ordinaryMarkedLocalBox 1 ↔
      u ∈ ordinaryMarkedLocalBox a := by
    simp only [ordinaryMarkedLocalBox, mem_prod, mem_Ioc, mul_one, ← div_eq_mul_inv,
      lt_div_iff₀ ha, div_le_iff₀ ha]
  have hKernel : ordinaryMarkedRescaledLocalKernel n leaves =
      (J ×ˢ J).indicator (fun u : ℝ × ℝ => f (u.1 * a⁻¹, u.2 * a⁻¹)) := by
    funext u
    by_cases hU : u ∈ ordinaryMarkedLocalBox a
    · have hJ : u ∈ J ×ˢ J := by
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hU
        have hEnd : (Real.pi / 2) * a ≤ Real.pi * a :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) ha.le
        exact ⟨⟨by linarith, h2.trans hEnd⟩, ⟨by linarith, h4.trans hEnd⟩⟩
      unfold ordinaryMarkedRescaledLocalKernel f
      rw [indicator_of_mem hU, indicator_of_mem hJ, indicator_of_mem ((hSame u).mpr hU),
        markedFourierIntegrand_centered]
      rw [mul_comm u.1, mul_comm u.2]
      rfl
    · have hNot : (u.1 * a⁻¹, u.2 * a⁻¹) ∉ ordinaryMarkedLocalBox 1 :=
        fun h => hU ((hSame u).mp h)
      unfold ordinaryMarkedRescaledLocalKernel f
      rw [indicator_of_notMem hU]
      by_cases hJ : u ∈ J ×ˢ J
      · rw [indicator_of_mem hJ, indicator_of_notMem hNot]
      · rw [indicator_of_notMem hJ]
  rw [hKernel, integerPairBridgeFourier_scale ha f hf]
  unfold f
  rw [integral_indicator (measurableSet_ordinaryMarkedLocalBox 1)]
  rw [show a^2 = (n : ℝ) from Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem markedFourierTail_tendsto_zero (leaves : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) • (∫ θ in (ordinaryMarkedLocalBox 1)ᶜ,
        markedFourierIntegrand n (leaves n) θ
          ∂(integerBridgeFourierWindow.prod integerBridgeFourierWindow))) atTop (𝓝 0) := by
  let ρ := integerBridgeFourierWindow.prod integerBridgeFourierWindow
  let J := Ioc (-Real.pi) Real.pi
  let K := ordinaryMarkedLocalBox 1
  let ν := ρ.restrict Kᶜ
  have hPi := Real.pi_pos
  have hOrder : -Real.pi ≤ Real.pi := by linarith
  have hρ : ρ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (J ×ˢ J) := by
    unfold ρ J integerBridgeFourierWindow
    rw [Set.uIoc_of_le hOrder, Measure.prod_restrict]
  let : IsFiniteMeasure ρ := by
    unfold ρ integerBridgeFourierWindow
    rw [Set.uIoc_of_le hOrder]
    infer_instance
  have hK := measurableSet_ordinaryMarkedLocalBox 1
  obtain ⟨q, hq₀, hq₁, hQ⟩ := actualBCMarkedOffspring_characteristic_uniform_tail
    (Real.pi / 2) (half_pos hPi)
  have hWindow : ∀ᵐ t ∂ν, t ∈ J ×ˢ J := by
    apply ae_restrict_of_ae
    rw [hρ]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hAway : ∀ᵐ t ∂ν, t ∈ Kᶜ := ae_restrict_mem hK.compl
  have hPhase (n : ℕ) : ∀ᵐ t ∂ν, ‖markedFourierIntegrand n (leaves n) t‖ ≤ q^n := by
    filter_upwards [hWindow, hAway] with t ht hAway
    have h1 : |t.1| ≤ Real.pi := abs_le.mpr ⟨ht.1.1.le, ht.1.2⟩
    have h2 : |t.2| ≤ Real.pi := abs_le.mpr ⟨ht.2.1.le, ht.2.2⟩
    have hDist : Real.pi / 2 ≤ ‖t‖ := by
      by_contra! h
      have h₁ : |t.1| < Real.pi / 2 := (le_max_left ‖t.1‖ ‖t.2‖).trans_lt h
      have h₂ : |t.2| < Real.pi / 2 := (le_max_right ‖t.1‖ ‖t.2‖).trans_lt h
      apply hAway
      simpa only [K, ordinaryMarkedLocalBox, mem_prod, mem_Ioc, mul_one] using
        And.intro ⟨(abs_lt.mp h₁).1, (abs_lt.mp h₁).2.le⟩
          ⟨(abs_lt.mp h₂).1, (abs_lt.mp h₂).2.le⟩
    rw [markedFourierIntegrand, norm_mul, norm_integerPairBridgePhase, mul_one, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQ t h1 h2 hDist) _
  let q' := (q + 1) / 2
  have hq'₀ : 0 < q' := by dsimp [q']; linarith
  have hq'₁ : q' < 1 := by dsimp [q']; linarith
  have hqq' : q ≤ q' := by dsimp [q']; linarith
  let k := -Real.log q'
  have hk : 0 < k := neg_pos.mpr (Real.log_neg hq'₀ hq'₁)
  have hGeom : Tendsto (fun n : ℕ => (n : ℝ) * q'^n) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hEq (n : ℕ) : Real.exp (-k * (n : ℝ)) = q'^n := by
      rw [show -k * (n : ℝ) = (n : ℝ) * Real.log q' by dsimp [k]; ring,
        Real.exp_nat_mul, Real.exp_log hq'₀]
    simpa only [Function.comp_def, Real.rpow_one, hEq] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using hGeom.mul_const (ν.real univ))
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  change (n : ℝ) * ‖∫ t, markedFourierIntegrand n (leaves n) t ∂ν‖ ≤ _
  have hBound := norm_integral_le_of_norm_le_const (hPhase n)
  have hPow : q^n * ν.real univ ≤ q'^n * ν.real univ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀ hqq' _) measureReal_nonneg
  exact (mul_le_mul_of_nonneg_left (hBound.trans hPow) (Nat.cast_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm

/-- Local limit of the original angular-tree joint length and leaf masses
in the bounded centered leaf-count regime. The limiting integral is the
Fourier transform of the actual centered marked covariance. -/
theorem originalOrdinaryMarked_length_leaves_local_limit (leaves : ℕ → ℕ) (d : ℝ)
    (hResidual : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ *
      ordinaryMarkedLeafResidual n (leaves n)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * (criticalTreeMeasure (Real.pi / 2)).real
      {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves n}) atTop
      (𝓝 (((∫ u, Complex.exp (-(actualBCMarkedProjectionVariance u : ℂ) / 2) *
          Complex.exp ((-(d * u.2 : ℝ) : ℂ) * Complex.I)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))).re) / (2 * Real.pi)^2)) := by
  let ρ := integerBridgeFourierWindow.prod integerBridgeFourierWindow
  let K := ordinaryMarkedLocalBox 1
  let f (n : ℕ) := markedFourierIntegrand n (leaves n)
  have hLoc := ordinaryMarkedRescaledLocalIntegral_tendsto leaves d hResidual
  have hTail := markedFourierTail_tendsto_zero leaves
  have h := hLoc.add hTail
  simp only [add_zero] at h
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp h
  have hScaled := hRe.div_const ((2 * Real.pi)^2)
  apply hScaled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  let : IsFiniteMeasure ρ := by
    unfold ρ integerBridgeFourierWindow
    have hOrder : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [Set.uIoc_of_le hOrder]
    infer_instance
  have hInt : Integrable (f n) ρ := by
    refine Integrable.of_bound (measurable_markedFourierIntegrand _ _).aestronglyMeasurable 1 ?_
    apply Filter.Eventually.of_forall
    intro t
    change ‖markedFourierIntegrand n (leaves n) t‖ ≤ 1
    rw [markedFourierIntegrand, norm_mul, norm_integerPairBridgePhase, mul_one, norm_pow]
    let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
    have hBound : ‖actualBCMarkedOffspringCharacteristic t‖ ≤ 1 := by
      have hB := norm_integral_le_of_norm_le_const (μ := actualBCMarkedOffspring)
        (Filter.Eventually.of_forall fun m =>
          (norm_integerPairBridgePhase (actualBCMarkedOffspringStep m) t).le)
      simpa only [probReal_univ, one_mul, actualBCMarkedOffspringCharacteristic,
        integerPairBridgeCharacteristic] using hB
    simpa using pow_le_pow_left₀ (norm_nonneg _) hBound n
  have hMerge : (n : ℝ) • (∫ t in K, f n t ∂ρ) + (n : ℝ) • (∫ t in Kᶜ, f n t ∂ρ) =
      (n : ℝ) • ∫ t, f n t ∂ρ := by
    rw [← smul_add, integral_add_compl (measurableSet_ordinaryMarkedLocalBox 1) hInt]
  have hFourier : (∫ t, f n t ∂ρ) =
      ((n : ℝ) * (criticalTreeMeasure (Real.pi / 2)).real
        {t | (ordinaryMarkedWordReadout t).length = n ∧ t.1.numLeaves = leaves n}) •
      ((2 * Real.pi : ℂ)^2) := actualBCMarkedOffspring_leaf_bridge_fourier (n := n) (leaves n)
  change (((∫ u, ordinaryMarkedRescaledLocalKernel n (leaves n) u
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) +
        (n : ℝ) • (∫ t in Kᶜ, f n t ∂ρ)).re) / (2 * Real.pi)^2 = _
  rw [rescaledLocalIntegral_eq_markedFourier n (leaves n) hn, hMerge, hFourier, ← mul_smul]
  have hSq : (2 * Real.pi : ℂ)^2 = (((2 * Real.pi)^2 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hSq, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [Real.pi_ne_zero]

end WP.V5.Brownian.BC.OrdinaryOffspring
