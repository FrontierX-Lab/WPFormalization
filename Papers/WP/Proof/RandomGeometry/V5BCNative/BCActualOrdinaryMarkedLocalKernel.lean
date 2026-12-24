import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedGaussianCharacter
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedGaussianBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedFourierTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated convergence of the original physical-leaf bridge Fourier
kernel in the rescaled neighborhood of its unique unit frequency. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- Center the target original leaf count in units of the marked walk's
true vertex count. -/
def ordinaryMarkedLeafResidual (n leaves : ℕ) : ℝ :=
  (leaves : ℝ) - n * actualBCMarkedRedMean

/-- The part of the Fourier square on which the original joint lattice
character has a Gaussian bound. -/
def ordinaryMarkedLocalBox (a : ℝ) : Set (ℝ × ℝ) :=
  Ioc (-(Real.pi / 2) * a) ((Real.pi / 2) * a) ×ˢ
    Ioc (-(Real.pi / 2) * a) ((Real.pi / 2) * a)

theorem measurableSet_ordinaryMarkedLocalBox (a : ℝ) : MeasurableSet (ordinaryMarkedLocalBox a) :=
  measurableSet_Ioc.prod measurableSet_Ioc

/-- The rescaled original Fourier kernel in the local square, including
both original endpoint conditions. -/
def ordinaryMarkedRescaledLocalKernel (n leaves : ℕ) (u : ℝ × ℝ) : ℂ :=
  let scale := Real.sqrt (n : ℝ)
  let θ := scale⁻¹ • u
  (ordinaryMarkedLocalBox scale).indicator (fun _ =>
    (actualBCMarkedCenteredCharacteristic θ)^n *
      Complex.exp (((θ.1 - ordinaryMarkedLeafResidual n leaves * θ.2 : ℝ) : ℂ) * Complex.I)) u

/-- The exact compactly supported local kernel is measurable. -/
theorem measurable_ordinaryMarkedRescaledLocalKernel (n leaves : ℕ) :
    Measurable (ordinaryMarkedRescaledLocalKernel n leaves) := by
  let a := Real.sqrt (n : ℝ)
  have hScale : Measurable (fun u : ℝ × ℝ => a⁻¹ • u) := by fun_prop
  have hChar : Continuous actualBCMarkedCenteredCharacteristic := by
    unfold actualBCMarkedCenteredCharacteristic
    exact actualBCMarkedOffspring_characteristic_continuous.mul (by fun_prop)
  have hPhase : Measurable (fun t : ℝ × ℝ =>
      Complex.exp (((t.1 - ordinaryMarkedLeafResidual n leaves * t.2 : ℝ) : ℂ) * Complex.I)) :=
    by fun_prop
  have hCore := ((hChar.measurable.comp hScale).pow_const n).mul (hPhase.comp hScale)
  exact hCore.indicator (measurableSet_ordinaryMarkedLocalBox a)

private theorem ordinaryMarkedRescaledLocalKernel_bound {c : ℝ} (hc : 0 < c)
    (hDamping : ∀ t u : ℝ, |t| ≤ Real.pi / 2 → |u| ≤ Real.pi / 2 →
      ‖actualBCMarkedOffspringCharacteristic (t, u)‖ ≤ Real.exp (-c * ‖(t, u)‖^2))
    {n : ℕ} (hn : 0 < n) (leaves : ℕ) (u : ℝ × ℝ) :
    ‖ordinaryMarkedRescaledLocalKernel n leaves u‖ ≤
      Real.exp (-(c / 2) * (u.1^2 + u.2^2)) := by
  let a := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hNorm : u.1^2 + u.2^2 ≤ 2 * ‖u‖^2 := by
    have h1 : |u.1| ≤ ‖u‖ := by
      rw [Prod.norm_def, ← Real.norm_eq_abs]
      exact le_max_left _ _
    have h2 : |u.2| ≤ ‖u‖ := by
      rw [Prod.norm_def, ← Real.norm_eq_abs]
      exact le_max_right _ _
    have h1sq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h1
    have h2sq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h2
    rw [sq_abs] at h1sq h2sq
    linarith
  by_cases hU : u ∈ ordinaryMarkedLocalBox a
  · have hBounds (v : ℝ) (hv : v ∈ Ioc (-(Real.pi / 2) * a) ((Real.pi / 2) * a)) :
        |a⁻¹ * v| ≤ Real.pi / 2 := by
      rw [abs_le, mul_comm, ← div_eq_mul_inv, le_div_iff₀ ha, div_le_iff₀ ha]
      exact ⟨hv.1.le, hv.2⟩
    have hb1 := hBounds u.1 hU.1
    have hb2 := hBounds u.2 hU.2
    have h := hDamping _ _ hb1 hb2
    change ‖(ordinaryMarkedLocalBox a).indicator (fun _ =>
      (actualBCMarkedCenteredCharacteristic (a⁻¹ • u))^n *
        Complex.exp (((((a⁻¹ • u : ℝ × ℝ)).1 -
          ordinaryMarkedLeafResidual n leaves * ((a⁻¹ • u : ℝ × ℝ)).2 : ℝ) : ℂ) * Complex.I)) u‖ ≤ _
    rw [indicator_of_mem hU, norm_mul]
    have hPhase (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    rw [hPhase, mul_one, norm_pow]
    have hCenter (v : ℝ × ℝ) : ‖actualBCMarkedCenteredCharacteristic v‖ =
        ‖actualBCMarkedOffspringCharacteristic v‖ := by
      rw [actualBCMarkedCenteredCharacteristic, norm_mul]
      have hP := hPhase (-(v.2 * actualBCMarkedRedMean))
      rw [Complex.ofReal_neg] at hP
      rw [hP, mul_one]
    rw [hCenter]
    change ‖actualBCMarkedOffspringCharacteristic (a⁻¹ * u.1, a⁻¹ * u.2)‖ ^ n ≤ _
    apply (pow_le_pow_left₀ (norm_nonneg _) h n).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change (n : ℝ) * (-c * ‖a⁻¹ • u‖ ^ 2) ≤ _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      show a^2 = (n : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
    have hNonzero : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hEq : (n : ℝ) * (-c * ((n : ℝ)⁻¹ * ‖u‖^2)) = -c * ‖u‖^2 := by
      field_simp [hNonzero]
    rw [hEq]
    nlinarith [mul_le_mul_of_nonneg_left hNorm hc.le]
  · unfold ordinaryMarkedRescaledLocalKernel
    rw [indicator_of_notMem hU, norm_zero]
    exact (Real.exp_pos _).le

private theorem ordinaryMarkedRescaledLocalKernel_tendsto (leaves : ℕ → ℕ) (d : ℝ)
    (hResidual : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ *
      ordinaryMarkedLeafResidual n (leaves n)) atTop (𝓝 d)) (u : ℝ × ℝ) :
    Tendsto (fun n => ordinaryMarkedRescaledLocalKernel n (leaves n) u) atTop
      (𝓝 (Complex.exp (-(actualBCMarkedProjectionVariance u : ℂ) / 2) *
        Complex.exp ((-(d * u.2 : ℝ) : ℂ) * Complex.I))) := by
  let a (n : ℕ) := Real.sqrt (n : ℝ)
  have hSqrt : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hSqrt
  have hPhaseArg : Tendsto (fun n => (a n)⁻¹ * u.1 -
      (a n)⁻¹ * ordinaryMarkedLeafResidual n (leaves n) * u.2) atTop (𝓝 (-(d * u.2))) := by
    simpa using (hInv.mul_const u.1).sub (hResidual.mul_const u.2)
  have hPhaseContinuity : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) := by
    fun_prop
  have hPhase := (hPhaseContinuity.continuousAt (x := -(d * u.2))).tendsto.comp hPhaseArg
  have hBox : ∀ᶠ n in atTop, u ∈ ordinaryMarkedLocalBox (a n) := by
    have hSize : Tendsto (fun n => (Real.pi / 2) * a n) atTop atTop :=
      hSqrt.const_mul_atTop (half_pos Real.pi_pos)
    filter_upwards [(tendsto_atTop.1 hSize) (|u.1| + |u.2| + 1)] with n hn
    change (_ < u.1 ∧ u.1 ≤ _) ∧ (_ < u.2 ∧ u.2 ≤ _)
    exact ⟨⟨by linarith [neg_abs_le u.1, abs_nonneg u.2],
        by linarith [le_abs_self u.1, abs_nonneg u.2]⟩,
      ⟨by linarith [neg_abs_le u.2, abs_nonneg u.1],
        by linarith [le_abs_self u.2, abs_nonneg u.1]⟩⟩
  have h := (actualBCMarkedCenteredCharacteristic_pow_tendsto u).mul hPhase
  simp only [Complex.ofReal_neg] at h
  apply h.congr'
  filter_upwards [hBox] with n hn
  unfold ordinaryMarkedRescaledLocalKernel
  rw [indicator_of_mem hn]
  have hArg : (a n)⁻¹ * u.1 - (a n)⁻¹ * ordinaryMarkedLeafResidual n (leaves n) * u.2 =
      ((a n)⁻¹ • u).1 - ordinaryMarkedLeafResidual n (leaves n) * ((a n)⁻¹ • u).2 := by
    change _ = (a n)⁻¹ * u.1 - ordinaryMarkedLeafResidual n (leaves n) * ((a n)⁻¹ * u.2)
    ring
  change (actualBCMarkedCenteredCharacteristic ((a n)⁻¹ * u.1, (a n)⁻¹ * u.2))^n *
    Complex.exp (((((a n)⁻¹ * u.1 -
      (a n)⁻¹ * ordinaryMarkedLeafResidual n (leaves n) * u.2 : ℝ) : ℂ)) * Complex.I) = _
  rw [hArg]
  rfl

/-- The local part of the original joint leaf bridge inversion converges
to its centered Gaussian integral, with the original physical target shift. -/
theorem ordinaryMarkedRescaledLocalIntegral_tendsto (leaves : ℕ → ℕ) (d : ℝ)
    (hResidual : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ *
      ordinaryMarkedLeafResidual n (leaves n)) atTop (𝓝 d)) :
    Tendsto (fun n => ∫ u, ordinaryMarkedRescaledLocalKernel n (leaves n) u
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) atTop
      (𝓝 (∫ u, Complex.exp (-(actualBCMarkedProjectionVariance u : ℂ) / 2) *
          Complex.exp ((-(d * u.2 : ℝ) : ℂ) * Complex.I)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)))) := by
  obtain ⟨c, hc, hDamping⟩ := actualBCMarkedOffspring_characteristic_gaussian_damping
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ × ℝ => Real.exp (-(c / 2) * (u.1^2 + u.2^2))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n =>
      (measurable_ordinaryMarkedRescaledLocalKernel n (leaves n)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Eventually.of_forall (ordinaryMarkedRescaledLocalKernel_bound hc hDamping hn (leaves n))
  · have hG := integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)
    convert hG.mul_prod hG using 1
    funext u
    rw [← Real.exp_add]
    congr 1
    ring
  · exact Eventually.of_forall (ordinaryMarkedRescaledLocalKernel_tendsto leaves d hResidual)

end WP.V5.Brownian.BC.OrdinaryOffspring
