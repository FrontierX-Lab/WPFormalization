import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedGaussianBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedFourierTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedCovariance

/-! The original marked bridge Fourier kernel on the whole scaled fundamental square. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The true joint characteristic function has a Gaussian modulus bound
on its full fundamental domain. -/
theorem actualBCMarkedOffspring_characteristic_gaussian_fundamental :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ × ℝ, |θ.1| ≤ Real.pi → |θ.2| ≤ Real.pi →
      ‖actualBCMarkedOffspringCharacteristic θ‖ ≤ Real.exp (-c * ‖θ‖^2) := by
  obtain ⟨c₀, hc₀, hLocal⟩ := actualBCMarkedOffspring_characteristic_gaussian_damping
  obtain ⟨q, hq₀, hq₁, hFar⟩ := actualBCMarkedOffspring_characteristic_uniform_tail
    (Real.pi / 2) (half_pos Real.pi_pos)
  let q' := (q + 1) / 2
  have hq'₀ : 0 < q' := by dsimp [q']; linarith
  have hq'₁ : q' < 1 := by dsimp [q']; linarith
  have hqq' : q ≤ q' := by dsimp [q']; linarith
  let c₁ := -Real.log q' / Real.pi^2
  have hc₁ : 0 < c₁ := div_pos (neg_pos.mpr (Real.log_neg hq'₀ hq'₁)) (sq_pos_of_pos Real.pi_pos)
  let c := min c₀ c₁
  refine ⟨c, lt_min hc₀ hc₁, fun θ hθ₁ hθ₂ => ?_⟩
  have hNorm : ‖θ‖ = max |θ.1| |θ.2| := by simp only [Prod.norm_def, Real.norm_eq_abs]
  by_cases hNear : ‖θ‖ ≤ Real.pi / 2
  · rw [hNorm] at hNear
    have h₁ : |θ.1| ≤ Real.pi / 2 := (le_max_left _ _).trans hNear
    have h₂ : |θ.2| ≤ Real.pi / 2 := (le_max_right _ _).trans hNear
    exact (hLocal _ _ h₁ h₂).trans <| Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)
  · have hn : ‖θ‖ ≤ Real.pi := hNorm.trans_le (max_le hθ₁ hθ₂)
    have hqExp : q' = Real.exp (-c₁ * Real.pi^2) := by
      rw [show -c₁ * Real.pi^2 = Real.log q' by dsimp [c₁]; field_simp [Real.pi_ne_zero],
        Real.exp_log hq'₀]
    refine (hFar θ hθ₁ hθ₂ (le_of_lt (lt_of_not_ge hNear))).trans
      (hqq'.trans (hqExp.trans_le (Real.exp_le_exp.mpr ?_)))
    have hSq := (sq_le_sq₀ (norm_nonneg θ) Real.pi_pos.le).2 hn
    simpa only [neg_mul] using neg_le_neg
      ((mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hSq hc₁.le))

/-- The original fundamental square at the central limit scale. -/
def actualMarkedScaledFourierSquare (a : ℝ) : Set (ℝ × ℝ) :=
  Ioc (-Real.pi * a) (Real.pi * a) ×ˢ Ioc (-Real.pi * a) (Real.pi * a)

private theorem measurableSet_actualMarkedScaledFourierSquare (a : ℝ) :
    MeasurableSet (actualMarkedScaledFourierSquare a) := measurableSet_Ioc.prod measurableSet_Ioc

/-- The full rescaled centered characteristic kernel of the actual marked steps. -/
def actualMarkedBridgeCenteredKernel (n : ℕ) (u : ℝ × ℝ) : ℂ :=
  let a := Real.sqrt (n : ℝ)
  (actualMarkedScaledFourierSquare a).indicator
    (fun x => (actualBCMarkedCenteredCharacteristic (a⁻¹ • x))^n) u

/-- The limiting characteristic kernel of the actual marked covariance. -/
def actualMarkedBridgeGaussianKernel (u : ℝ × ℝ) : ℂ :=
  Complex.exp (-(actualBCMarkedProjectionVariance u : ℂ) / 2)

/-- Measurability of the full rescaled original Fourier kernel. -/
theorem measurable_actualMarkedBridgeCenteredKernel (n : ℕ) :
    Measurable (actualMarkedBridgeCenteredKernel n) := by
  let a := Real.sqrt (n : ℝ)
  have hChar : Continuous actualBCMarkedCenteredCharacteristic := by
    unfold actualBCMarkedCenteredCharacteristic
    exact actualBCMarkedOffspring_characteristic_continuous.mul (by fun_prop)
  have hScale : Measurable (fun u : ℝ × ℝ => a⁻¹ • u) := by fun_prop
  exact ((hChar.measurable.comp hScale).pow_const n).indicator
    (measurableSet_actualMarkedScaledFourierSquare _)

/-- Measurability of the Gaussian kernel of the actual covariance. -/
theorem measurable_actualMarkedBridgeGaussianKernel :
    Measurable actualMarkedBridgeGaussianKernel := by
  have hQ : Measurable actualBCMarkedProjectionVariance := by
    rw [show actualBCMarkedProjectionVariance = fun u : ℝ × ℝ =>
      actualBCMarkedProjectionVariance (1, 0) * u.1^2 +
        2 * actualBCMarkedCrossCovariance * u.1 * u.2 +
        actualBCMarkedProjectionVariance (0, 1) * u.2^2 from
      funext fun u => actualBCMarkedProjectionVariance_quadratic u.1 u.2]
    fun_prop
  unfold actualMarkedBridgeGaussianKernel
  fun_prop

private theorem actualMarkedBridgeCenteredKernel_bound {c : ℝ} (hc : 0 < c)
    (hDamp : ∀ θ : ℝ × ℝ, |θ.1| ≤ Real.pi → |θ.2| ≤ Real.pi →
      ‖actualBCMarkedOffspringCharacteristic θ‖ ≤ Real.exp (-c * ‖θ‖^2))
    {n : ℕ} (hn : 0 < n) (u : ℝ × ℝ) :
    ‖actualMarkedBridgeCenteredKernel n u‖ ≤ Real.exp (-(c / 2) * (u.1^2 + u.2^2)) := by
  let a := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hNorm : u.1^2 + u.2^2 ≤ 2 * ‖u‖^2 := by
    have h1 : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have h2 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have h1sq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h1
    have h2sq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h2
    rw [sq_abs] at h1sq h2sq
    linarith
  by_cases hu : u ∈ actualMarkedScaledFourierSquare a
  · have hBounds (v : ℝ) (hv : v ∈ Ioc (-Real.pi * a) (Real.pi * a)) :
        |a⁻¹ * v| ≤ Real.pi := by
      rw [abs_le, mul_comm, ← div_eq_mul_inv, le_div_iff₀ ha, div_le_iff₀ ha]
      exact ⟨hv.1.le, hv.2⟩
    have hCenter (v : ℝ × ℝ) : ‖actualBCMarkedCenteredCharacteristic v‖ =
        ‖actualBCMarkedOffspringCharacteristic v‖ := by
      simp [actualBCMarkedCenteredCharacteristic, Complex.norm_exp, Complex.mul_re]
    have h := hDamp (a⁻¹ • u) (hBounds u.1 hu.1) (hBounds u.2 hu.2)
    unfold actualMarkedBridgeCenteredKernel
    change ‖(actualMarkedScaledFourierSquare a).indicator
      (fun x => (actualBCMarkedCenteredCharacteristic (a⁻¹ • x)) ^ n) u‖ ≤ _
    rw [indicator_of_mem hu, norm_pow, hCenter]
    apply (pow_le_pow_left₀ (norm_nonneg _) h n).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      show a^2 = (n : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
    have hNonzero : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hEq : (n : ℝ) * (-c * ((n : ℝ)⁻¹ * ‖u‖^2)) = -c * ‖u‖^2 := by
      field_simp [hNonzero]
    rw [hEq]
    nlinarith [mul_le_mul_of_nonneg_left hNorm hc.le]
  · unfold actualMarkedBridgeCenteredKernel
    rw [indicator_of_notMem hu, norm_zero]
    exact (Real.exp_pos _).le

private theorem actualMarkedBridgeCenteredKernel_tendsto (u : ℝ × ℝ) :
    Tendsto (fun n => actualMarkedBridgeCenteredKernel n u) atTop
      (𝓝 (actualMarkedBridgeGaussianKernel u)) := by
  have hSize : Tendsto (fun n : ℕ => Real.pi * Real.sqrt (n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos
  have hBox : ∀ᶠ n : ℕ in atTop, u ∈ actualMarkedScaledFourierSquare (Real.sqrt (n : ℝ)) := by
    filter_upwards [(tendsto_atTop.1 hSize) (|u.1| + |u.2| + 1)] with n hn
    change (_ < u.1 ∧ u.1 ≤ _) ∧ (_ < u.2 ∧ u.2 ≤ _)
    exact ⟨⟨by linarith [neg_abs_le u.1, abs_nonneg u.2],
        by linarith [le_abs_self u.1, abs_nonneg u.2]⟩,
      ⟨by linarith [neg_abs_le u.2, abs_nonneg u.1],
        by linarith [le_abs_self u.2, abs_nonneg u.1]⟩⟩
  apply (actualBCMarkedCenteredCharacteristic_pow_tendsto u).congr'
  filter_upwards [hBox] with n hn
  unfold actualMarkedBridgeCenteredKernel
  rw [indicator_of_mem hn]
  rfl

/-- Cubic angular branching has an integrable Gaussian bound on the original
joint bridge kernel and its limit across the entire Fourier plane. -/
theorem actualMarkedBridge_kernels_domination :
    ∃ g : ℝ × ℝ → ℝ, Integrable g ((volume : Measure ℝ).prod (volume : Measure ℝ)) ∧
      (∀ n : ℕ, 0 < n → ∀ u, ‖actualMarkedBridgeCenteredKernel n u‖ ≤ g u) ∧
      (∀ u, ‖actualMarkedBridgeGaussianKernel u‖ ≤ g u) := by
  obtain ⟨c, hc, hDamp⟩ := actualBCMarkedOffspring_characteristic_gaussian_fundamental
  let g (u : ℝ × ℝ) := Real.exp (-(c / 2) * (u.1^2 + u.2^2))
  refine ⟨g, ?_, fun n hn u => actualMarkedBridgeCenteredKernel_bound hc hDamp hn u, ?_⟩
  · have hG := integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)
    convert hG.mul_prod hG using 1
    funext u
    unfold g
    rw [← Real.exp_add]
    congr 1
    ring
  · intro u
    apply le_of_tendsto (actualMarkedBridgeCenteredKernel_tendsto u).norm
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact actualMarkedBridgeCenteredKernel_bound hc hDamp hn u

/-- The scaled centered kernel of the true marked steps converges in
Lebesgue L¹ on the whole Fourier plane. -/
theorem actualMarkedBridge_centeredKernel_L1 :
    Tendsto (fun n : ℕ => ∫ u, ‖actualMarkedBridgeCenteredKernel n u -
        actualMarkedBridgeGaussianKernel u‖ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨g, hg, hgn, hgLimit⟩ := actualMarkedBridge_kernels_domination
  let M := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let f (n : ℕ) (u : ℝ × ℝ) :=
    ‖actualMarkedBridgeCenteredKernel n u - actualMarkedBridgeGaussianKernel u‖
  have hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) M :=
    Eventually.of_forall fun n =>
      (((measurable_actualMarkedBridgeCenteredKernel n).sub
        measurable_actualMarkedBridgeGaussianKernel).norm).aestronglyMeasurable
  have hBound : ∀ᶠ n in atTop, ∀ᵐ u ∂M, ‖f n u‖ ≤ 2 * g u := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply Eventually.of_forall
    intro u
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by linarith [hgn n hn u, hgLimit u])
  have hPoint : ∀ᵐ u ∂M, Tendsto (fun n => f n u) atTop (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro u
    have hConst : Tendsto (fun _ : ℕ => actualMarkedBridgeGaussianKernel u) atTop
        (𝓝 (actualMarkedBridgeGaussianKernel u)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using
      ((actualMarkedBridgeCenteredKernel_tendsto u).sub hConst).norm
  simpa only [f, M, integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun u => 2 * g u)
      hMeas hBound (hg.const_mul 2) hPoint

end WP.V5.Brownian.BC.OrdinaryOffspring
