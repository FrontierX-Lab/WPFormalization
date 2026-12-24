import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOffspringMoments
import Papers.WP.Proof.Analysis.GaussianLatticeFourierTransfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fourier local limit for the actual ordinary Budd–Curien offspring walk.
The cut-off integral is taken on its original fundamental lattice domain. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal Topology Real Interval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.CutRootComparison

local notation "μ" => actualBCOffspringIncrement
local notation "σ" => actualBCOffspringSigma

private def bridgeScale (n : ℕ) : ℝ := σ * Real.sqrt (n : ℝ)

private theorem bridgeScale_pos {n : ℕ} (hn : 0 < n) : 0 < bridgeScale n :=
  mul_pos actualBCOffspringSigma_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))

private theorem bridgeScale_tendsto : Tendsto bridgeScale atTop atTop :=
  ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    actualBCOffspringSigma_pos)

private def rescaledBridgeKernel (n : ℕ) : ℝ → ℂ :=
  (Ioc (-Real.pi * bridgeScale n) (Real.pi * bridgeScale n)).indicator fun u =>
    integerBridgeCharacteristic μ (u * (bridgeScale n)⁻¹) ^ n *
      integerBridgePhase 1 (u * (bridgeScale n)⁻¹)

private theorem rescaledBridgeKernel_measurable (n : ℕ) : Measurable (rescaledBridgeKernel n) := by
  apply Measurable.indicator _ measurableSet_Ioc
  have hΦ := actualBCOffspring_characteristic_continuous.measurable
  have hPhase : Measurable (integerBridgePhase 1) := by
    unfold integerBridgePhase
    fun_prop
  exact ((hΦ.comp (measurable_id.mul_const _)).pow_const n).mul
    (hPhase.comp (measurable_id.mul_const _))

private theorem rescaledBridgeKernel_bound {c : ℝ}
    (hDamping : ∀ t : ℝ, |t| ≤ Real.pi →
      ‖integerBridgeCharacteristic μ t‖ ≤ Real.exp (-c * t^2))
    {n : ℕ} (hn : 0 < n) (u : ℝ) :
    ‖rescaledBridgeKernel n u‖ ≤ Real.exp (-(c / σ^2) * u^2) := by
  by_cases hm : u ∈ Ioc (-Real.pi * bridgeScale n) (Real.pi * bridgeScale n)
  · have hs := bridgeScale_pos hn
    have hLow : -Real.pi ≤ u * (bridgeScale n)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hs]
      exact hm.1.le
    have hHigh : u * (bridgeScale n)⁻¹ ≤ Real.pi := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs]
      exact hm.2
    have hFourier := hDamping _ (abs_le.mpr ⟨hLow, hHigh⟩)
    rw [rescaledBridgeKernel, indicator_of_mem hm, norm_mul, norm_integerBridgePhase,
      mul_one, norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) hFourier n).trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    have hScaleSq : (bridgeScale n)^2 = σ^2 * (n : ℝ) := by
      rw [bridgeScale, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [mul_pow, inv_pow, hScaleSq]
    field_simp [actualBCOffspringSigma_pos.ne', Nat.cast_ne_zero.mpr hn.ne']
  · rw [rescaledBridgeKernel, indicator_of_notMem hm, norm_zero]
    exact (Real.exp_pos _).le

private theorem rescaledBridgeKernel_tendsto (u : ℝ) :
    Tendsto (fun n => rescaledBridgeKernel n u) atTop
      (𝓝 (Complex.exp (-(u : ℂ)^2 / 2))) := by
  have hΦ : Tendsto (fun n : ℕ =>
      integerBridgeCharacteristic μ (u * (bridgeScale n)⁻¹) ^ n) atTop
      (𝓝 (Complex.exp (-(u : ℂ)^2 / 2))) := by
    have hArg (n : ℕ) : u * (bridgeScale n)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ * (σ⁻¹ * u) := by
      rw [bridgeScale, ← div_eq_mul_inv, ← div_div, div_eq_mul_inv, div_eq_mul_inv]
      ring
    simpa only [hArg] using actualBCOffspring_characteristic_pow_tendsto u
  have hInv : Tendsto (fun n => (bridgeScale n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp bridgeScale_tendsto
  have hσ : Tendsto (fun n => u * (bridgeScale n)⁻¹) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hInv.const_mul u
  have hPhase : Continuous (integerBridgePhase 1) := by
    unfold integerBridgePhase
    fun_prop
  have h1 : Tendsto (fun n => integerBridgePhase 1 (u * (bridgeScale n)⁻¹)) atTop (𝓝 1) := by
    have hOne : integerBridgePhase 1 0 = 1 := by simp [integerBridgePhase]
    rw [← hOne]
    exact (hPhase.continuousAt (x:=0)).tendsto.comp hσ
  have hDom : Tendsto (fun n => Real.pi * bridgeScale n) atTop atTop :=
    bridgeScale_tendsto.const_mul_atTop Real.pi_pos
  have hIn : ∀ᶠ n in atTop, u ∈ Ioc (-Real.pi * bridgeScale n) (Real.pi * bridgeScale n) := by
    filter_upwards [(tendsto_atTop.1 hDom) (|u| + 1)] with n hn
    constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hexp := hΦ.mul h1
  rw [mul_one] at hexp
  apply hexp.congr'
  filter_upwards [hIn] with n hn
  rw [rescaledBridgeKernel, indicator_of_mem hn]

/-- The rescaled Fourier integral for the actual first passage converges to
its Gaussian limit. Both the distribution and the lattice scale are native. -/
private theorem rescaledBridgeIntegral_tendsto :
    Tendsto (fun n => ∫ u : ℝ, rescaledBridgeKernel n u) atTop
      (𝓝 (∫ u : ℝ, Complex.exp (-(u : ℂ)^2 / 2))) := by
  obtain ⟨c, hc, hDamping⟩ := actualBCOffspring_characteristic_gaussian_damping
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => Real.exp (-(c / σ^2) * u^2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun n => (rescaledBridgeKernel_measurable n).aestronglyMeasurable)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Eventually.of_forall (rescaledBridgeKernel_bound hDamping hn)
  · exact integrable_exp_neg_mul_sq (div_pos hc (sq_pos_of_pos actualBCOffspringSigma_pos))
  · exact Eventually.of_forall rescaledBridgeKernel_tendsto

/-- First-passage mass of the literal finite product increment law. Its
length-zero extension is zero, since the walk starts at zero. -/
def actualBCOffspringFirstPassageMass (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (Measure.pi (fun _ : Fin n => μ)).real (firstPassageWord n)

private theorem rescaledBridgeIntegral_eq_firstPassage (n : ℕ) (hn : 0 < n) :
    (∫ u : ℝ, rescaledBridgeKernel n u) =
      (((bridgeScale n * (n : ℝ) * actualBCOffspringFirstPassageMass n) *
        (2 * Real.pi) : ℝ) : ℂ) := by
  let J (t : ℝ) := integerBridgeCharacteristic μ t ^ n * integerBridgePhase 1 t
  have hs := bridgeScale_pos hn
  have hEnds : -Real.pi * bridgeScale n ≤ Real.pi * bridgeScale n :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hs.le
  have hIntegral : (∫ u : ℝ, rescaledBridgeKernel n u) =
      ∫ u in -Real.pi * bridgeScale n..Real.pi * bridgeScale n, J (u * (bridgeScale n)⁻¹) := by
    rw [rescaledBridgeKernel, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hEnds]
  have hChange : (∫ u in -Real.pi * bridgeScale n..Real.pi * bridgeScale n,
      J (u * (bridgeScale n)⁻¹)) = (bridgeScale n) • ∫ t in -Real.pi..Real.pi, J t := by
    rw [intervalIntegral.integral_comp_mul_right J (inv_ne_zero hs.ne'), inv_inv,
      mul_assoc (-Real.pi), mul_assoc Real.pi, mul_inv_cancel₀ hs.ne', mul_one, mul_one]
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [actualBCOffspringFirstPassageMass, dite_eq_right hn.ne', hIntegral, hChange,
    show (∫ t in -Real.pi..Real.pi, J t) = _ from actualBCOffspring_firstPassage_fourier (n := n)]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  ring

/-- The original ordinary offspring first-passage probabilities decay as
`n⁻³ᐟ²` with their exact positive standard deviation factor. -/
theorem actualBCOffspring_firstPassage_local_limit :
    Tendsto (fun n : ℕ =>
      (σ * Real.sqrt (n : ℝ)) * (n : ℝ) * actualBCOffspringFirstPassageMass n)
      atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹)) := by
  have hGauss : (∫ u : ℝ, Complex.exp (-(u : ℂ)^2 / 2)) =
      (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hRe (u : ℝ) : Complex.exp (-(u : ℂ)^2 / 2) =
      (Real.exp (-(1 / 2 : ℝ) * u^2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp_rw [hRe]
    rw [integral_complex_ofReal (f := fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u^2)),
      integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  have h := (Complex.continuous_re.continuousAt.tendsto.comp rescaledBridgeIntegral_tendsto)
  rw [hGauss] at h
  have hScaled := h.mul_const ((2 * Real.pi)⁻¹)
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have hLimit : (Real.sqrt (2 * Real.pi) : ℂ).re * (2 * Real.pi)⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    let s := Real.sqrt (2 * Real.pi)
    have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s^2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    rw [Complex.ofReal_re]
    change s * (2 * Real.pi)⁻¹ = s⁻¹
    rw [← hs2]
    field_simp [hs.ne']
  rw [hLimit] at hScaled
  apply hScaled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_def, rescaledBridgeIntegral_eq_firstPassage n hn, Complex.ofReal_re]
  dsimp only [bridgeScale]
  rw [mul_assoc, mul_inv_cancel₀ hπ, mul_one]

end WP.V5.Brownian.BC.OrdinaryOffspring
