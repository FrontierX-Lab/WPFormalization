/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableAmplitudeODE
import Mathlib.Analysis.Complex.SqrtDeriv

/-! The actual analytic fixed point reconstructs a genuine native solution. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction

def nativeGauge (z : ℂ) : ℂ := exp (-z) / sqrt z

def nativeLogDerivative (z : ℂ) : ℂ := -1 - 1 / (2 * z)

def stableNativeCandidate {s : Side} {R : ℝ} (A : StableSpace s R) (z : ℂ) : ℂ :=
  actualNativeSolution s z + nativeGauge z * stableExtend A z

lemma native_sqrt_sq (z : ℂ) : sqrt z ^ 2 = z :=
  Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)

lemma native_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : sqrt z ≠ 0 := by
  intro h
  have := native_sqrt_sq z
  simp [h] at this
  exact hz this.symm

lemma nativeGauge_hasDerivAt {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt nativeGauge (nativeGauge z * nativeLogDerivative z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hq := native_sqrt_sq z
  have hq0 := native_sqrt_ne_zero hz0
  have hs : HasDerivAt sqrt ((sqrt z)⁻¹ / 2) z := by
    convert Complex.hasDerivAt_sqrt hz using 1
    rw [Complex.sqrt, show (-1 / 2 : ℂ) = -(2⁻¹) by norm_num, cpow_neg]
  have he : HasDerivAt (fun w : ℂ => exp (-w)) (-exp (-z)) z := by
    simpa using ((hasDerivAt_id z).neg.cexp)
  change HasDerivAt ((fun w : ℂ => exp (-w)) / sqrt) _ z
  convert he.div hs hq0 using 1
  have halg (e q : ℂ) (hq0 : q ≠ 0) :
      ((-e) * q - e * (q⁻¹ / 2)) / q ^ 2 =
        (e / q) * (-1 - 1 / (2 * q ^ 2)) := by
    field_simp
  change exp (-z) / sqrt z * (-1 - 1 / (2 * z)) = _
  have halg₀ := halg (exp (-z)) (sqrt z) hq0
  rw [hq] at halg₀ ⊢
  exact halg₀.symm

lemma nativeLogDerivative_hasDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt nativeLogDerivative (1 / (2 * z ^ 2)) z := by
  have hi := ((hasDerivAt_id z).inv hz).const_mul (1 / 2 : ℂ)
  have hd := (hasDerivAt_const z (-1 : ℂ)).sub hi
  convert hd using 1
  · funext w
    dsimp [nativeLogDerivative]
    ring
  · dsimp
    field_simp
    ring

lemma nativeGauge_analytic : AnalyticOnNhd ℂ nativeGauge slitPlane := by
  apply (analyticOnNhd_iff_differentiableOn isOpen_slitPlane).mpr
  intro z hz
  exact (nativeGauge_hasDerivAt hz).differentiableAt.differentiableWithinAt

lemma nativeGauge_second_hasDerivAt {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (deriv nativeGauge)
      (nativeGauge z * (nativeLogDerivative z ^ 2 + 1 / (2 * z ^ 2))) z := by
  have he : deriv nativeGauge =ᶠ[𝓝 z] fun w => nativeGauge w * nativeLogDerivative w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (nativeGauge_hasDerivAt hw).deriv
  convert ((nativeGauge_hasDerivAt hz).mul
    (nativeLogDerivative_hasDerivAt (slitPlane_ne_zero hz))).congr_of_eventuallyEq he using 1
  ring

lemma stableNativeCandidate_continuousOn {s : Side} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R) :
    ContinuousOn (stableNativeCandidate A) (stableWedge s R) := by
  intro z hz
  exact (hh z hz).continuousAt.continuousWithinAt.add
    (((nativeGauge_analytic z (stableWedge_slit hR hz)).continuousAt.continuousWithinAt).mul
      (stableExtend_continuousOn A z hz))

lemma stableNativeCandidate_analytic {s : Side} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R)) :
    AnalyticOnNhd ℂ (stableNativeCandidate A) (stableInterior s R) := by
  intro z hz
  exact (hh z (stableInterior_subset s R hz)).add
    ((nativeGauge_analytic z (stableWedge_slit hR (stableInterior_subset s R hz))).mul (ha z hz))

lemma native_reconstruction_residual (z h₀ h₁ h₂ a₀ a₁ a₂ e f : ℂ) (hz : z ≠ 0) :
    (h₂ + e * ((nativeLogDerivative z ^ 2 + 1 / (2 * z ^ 2)) * a₀ +
      2 * nativeLogDerivative z * a₁ + a₂)) +
      (h₁ + e * (nativeLogDerivative z * a₀ + a₁)) / z - (h₀ + e * a₀) -
      (h₀ + e * a₀) ^ 2 / 2 - f =
    (h₂ + h₁ / z - h₀ - h₀ ^ 2 / 2 - f) +
      e * (a₂ - 2 * a₁ - (h₀ - 1 / (4 * z ^ 2)) * a₀ - e / 2 * a₀ ^ 2) := by
  unfold nativeLogDerivative
  field_simp
  ring

lemma stableNativeCandidate_deriv {s : Side} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    deriv (stableNativeCandidate A) z = deriv (actualNativeSolution s) z +
      nativeGauge z * (nativeLogDerivative z * stableExtend A z + deriv (stableExtend A) z) := by
  have hg := nativeGauge_hasDerivAt (stableWedge_slit hR (stableInterior_subset s R hz))
  have hd := (hh z (stableInterior_subset s R hz)).differentiableAt.hasDerivAt.add
    (hg.mul (ha z hz).differentiableAt.hasDerivAt)
  change deriv (actualNativeSolution s + nativeGauge * stableExtend A) z = _
  rw [hd.deriv]
  ring

lemma stableNativeCandidate_second_deriv {s : Side} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    deriv (deriv (stableNativeCandidate A)) z = deriv (deriv (actualNativeSolution s)) z +
      nativeGauge z * ((nativeLogDerivative z ^ 2 + 1 / (2 * z ^ 2)) * stableExtend A z +
        2 * nativeLogDerivative z * deriv (stableExtend A) z +
        deriv (deriv (stableExtend A)) z) := by
  have hslit := stableWedge_slit hR (stableInterior_subset s R hz)
  have hg := nativeGauge_hasDerivAt hslit
  have hg₂ := nativeGauge_second_hasDerivAt hslit
  have ha₁ := (ha z hz).differentiableAt.hasDerivAt
  have ha₂ := (ha.deriv z hz).differentiableAt.hasDerivAt
  have hh₂ := ((hh z (stableInterior_subset s R hz)).deriv).differentiableAt.hasDerivAt
  have he : deriv (stableNativeCandidate A) =ᶠ[𝓝 z] fun w =>
      deriv (actualNativeSolution s) w + deriv nativeGauge w * stableExtend A w +
        nativeGauge w * deriv (stableExtend A) w := by
    filter_upwards [(stableInterior_isOpen s R).mem_nhds hz] with w hw
    rw [stableNativeCandidate_deriv hR hh A ha hw,
      (nativeGauge_hasDerivAt (stableWedge_slit hR (stableInterior_subset s R hw))).deriv]
    ring
  have hd := ((hh₂.add (hg₂.mul ha₁)).add (hg.mul ha₂)).congr_of_eventuallyEq he
  rw [hg.deriv] at hd
  convert hd.deriv using 1
  ring

/-- The nonlinear fixed point reconstructs the original native scalar equation
on the open interior of the same actual background wedge. -/
theorem stableNativeCandidate_ode {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    deriv (deriv (stableNativeCandidate A)) z + deriv (stableNativeCandidate A) z / z -
      stableNativeCandidate A z - (stableNativeCandidate A z) ^ 2 / 2 -
      (392 / 625 : ℂ) / z ^ 4 = 0 := by
  have hzq := stableInterior_subset s R hz
  have hz0 := stableWedge_ne_zero hR hzq
  have hcoord : z / (PainleveNativeActual.action : ℂ) ∈ slitPlane := by
    apply Or.inl
    simpa using div_pos hz.1 PainleveNativeActual.action_pos
  have hhODE := actualNativeSolution_ode s z hcoord (hh z hzq)
  have hAODE := stableAmplitude_ode hR hD hh hp C A ha hfix hz
  have hforce : stableForcingExtend A z =
      (actualNativeSolution s z - 1 / (4 * z ^ 2)) * stableExtend A z +
        nativeGauge z / 2 * stableExtend A z ^ 2 := by
    dsimp [stableForcingExtend, stableNonlinearity, stableLinearPotential, nativeGauge]
    ring
  rw [hforce] at hAODE
  rw [stableNativeCandidate_second_deriv hR hh A ha hz,
    stableNativeCandidate_deriv hR hh A ha hz]
  change (deriv (deriv (actualNativeSolution s)) z + _) +
    (deriv (actualNativeSolution s) z + _) / z -
    (actualNativeSolution s z + nativeGauge z * stableExtend A z) -
    (actualNativeSolution s z + nativeGauge z * stableExtend A z) ^ 2 / 2 - _ = 0
  rw [native_reconstruction_residual _ _ _ _ _ _ _ _ _ hz0, hhODE]
  rw [hAODE]
  ring

lemma unweightedForcing_bound_at_radius {s : Side} {R D ρ : ℝ}
    (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) (z : WedgePoint s R) (hρz : ρ ≤ ‖(z : ℂ)‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖stableForcingExtend A ((z : ℂ) + (t : ℂ))‖ ≤ 2 * stableMajorant D ‖A‖ ρ t := by
  let w := horizontalShift z t
  have ha : ‖A w‖ ≤ ‖A‖ := A.norm_coe_le_norm w
  have hlin := horizontal_potential_majorant hD hρ z hρz hp ht
  have hquad := horizontal_quadratic_majorant hρ z hρz ht
  rw [← horizontalShift_val z ht]
  unfold stableForcingExtend
  rw [stableExtend_coe]
  unfold stableNonlinearity
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_pow]
  have hbound := add_le_add
    (mul_le_mul hlin ha (norm_nonneg _) (by positivity))
    (mul_le_mul hquad (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (sq_nonneg _) (by positivity))
  exact hbound.trans_eq (by unfold stableMajorant; ring)

lemma stableAmplitude_deriv_bound {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    ‖deriv (stableExtend A) z‖ ≤ 4 * D * ‖A‖ / ‖z‖ +
      ‖A‖ ^ 2 / (2 * Real.sqrt ‖z‖) := by
  have hzq := stableInterior_subset s R hz
  have hn : 0 < ‖z‖ := hR.trans_le hzq.2.2
  have hi := weightedForcing_integrable hR hD (by norm_num : (0 : ℝ) ≤ 1)
    hh hp A continuous_stableExpWeight (fun _ ht => stableExpWeight_norm_le ht) hzq
  rw [stableAmplitude_deriv_eq hR hD hh hp C A ha hfix hz, norm_neg]
  apply (norm_integral_le_integral_norm _).trans
  have hg : IntegrableOn (fun t => 2 * stableMajorant D ‖A‖ ‖z‖ t) (Ioi 0) :=
    (integrable_stableMajorant hn).const_mul 2
  have hbound : (∫ t : ℝ in Ioi 0,
      ‖stableExpWeight t * stableForcingExtend A (z + (t : ℂ))‖) ≤
      ∫ t : ℝ in Ioi 0, 2 * stableMajorant D ‖A‖ ‖z‖ t := by
    apply integral_mono_ae hi.norm hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul]
    have hb := mul_le_mul (stableExpWeight_norm_le ht.le)
      (unweightedForcing_bound_at_radius hD hn hp A ⟨z, hzq⟩ le_rfl ht.le)
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using hb
  apply hbound.trans_eq
  rw [integral_const_mul, integral_stableMajorant hn]
  ring

lemma positiveReal_mem_stableInterior {s : Side} {R t : ℝ} (hR : 0 < R) (ht : R < t) :
    (t : ℂ) ∈ stableInterior s R := by
  have ht0 := hR.trans ht
  refine ⟨by simpa using ht0, ?_, ?_⟩
  · simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    linarith
  · simpa only [Complex.norm_of_nonneg ht0.le] using ht

lemma stableAmplitude_positiveReal_limit {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    Tendsto (fun t : ℝ => stableExtend A (t : ℂ)) atTop (𝓝 C) := by
  have hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z) :=
    hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have h₁ : Tendsto (fun t : ℝ => 2 * D * ‖A‖ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun t : ℝ => ‖A‖ ^ 2 / (4 * Real.sqrt t)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖A‖ ^ 2 / 4)).div_atTop Real.tendsto_sqrt_atTop
    convert h using 1
    funext t
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (by simpa using h₁.add h₂)
  filter_upwards [eventually_gt_atTop R] with t ht
  have hz := stableInterior_subset s R (positiveReal_mem_stableInterior hR ht)
  have hb := fixed_stableAmplitude_error hR hD hc hp C A hfix ⟨(t : ℂ), hz⟩
  simpa only [stableExtend_eq_of_mem A hz, Complex.norm_of_nonneg (hR.trans ht).le] using hb

lemma stableAmplitude_positiveReal_deriv_limit {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    Tendsto (fun t : ℝ => deriv (stableExtend A) (t : ℂ)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => 4 * D * ‖A‖ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun t : ℝ => ‖A‖ ^ 2 / (2 * Real.sqrt t)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ‖A‖ ^ 2 / 2)).div_atTop Real.tendsto_sqrt_atTop
    convert h using 1
    funext t
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (by simpa using h₁.add h₂)
  filter_upwards [eventually_gt_atTop R] with t ht
  simpa only [Complex.norm_of_nonneg (hR.trans ht).le] using
    stableAmplitude_deriv_bound hR hD hh hp C A ha hfix (positiveReal_mem_stableInterior hR ht)

lemma nativeGauge_amplitude {z : ℂ} (hz : z ≠ 0) :
    sqrt z * exp z * nativeGauge z = 1 := by
  unfold nativeGauge
  rw [Complex.exp_neg]
  field_simp [native_sqrt_ne_zero hz, Complex.exp_ne_zero]

lemma stableNativeCandidate_difference_amplitude {s : Side} {R : ℝ} (hR : 0 < R)
    (A : StableSpace s R) {z : ℂ} (hz : z ∈ stableWedge s R) :
    sqrt z * exp z * (stableNativeCandidate A z - actualNativeSolution s z) =
      stableExtend A z := by
  have hg := nativeGauge_amplitude (stableWedge_ne_zero hR hz)
  dsimp only [stableNativeCandidate]
  calc
    _ = (sqrt z * exp z * nativeGauge z) * stableExtend A z := by ring
    _ = _ := by rw [hg, one_mul]

lemma stableNativeCandidate_derivative_difference_amplitude {s : Side} {R : ℝ}
    (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    sqrt z * exp z * (deriv (stableNativeCandidate A) z - deriv (actualNativeSolution s) z) =
      nativeLogDerivative z * stableExtend A z + deriv (stableExtend A) z := by
  rw [stableNativeCandidate_deriv hR hh A ha hz, add_sub_cancel_left]
  rw [← mul_assoc, nativeGauge_amplitude (stableWedge_ne_zero hR (stableInterior_subset s R hz)),
    one_mul]

/-- The positive-real exponential parameter concerns the difference from the same
canonical algebraic background, not the full native function. -/
theorem stableNativeCandidate_positiveReal_difference_limit {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    Tendsto (fun t : ℝ => sqrt (t : ℂ) * exp (t : ℂ) *
      (stableNativeCandidate A (t : ℂ) - actualNativeSolution s (t : ℂ))) atTop (𝓝 C) := by
  apply (stableAmplitude_positiveReal_limit hR hD hh hp C A hfix).congr'
  filter_upwards [eventually_gt_atTop R] with t ht
  exact (stableNativeCandidate_difference_amplitude hR A
    (stableInterior_subset s R (positiveReal_mem_stableInterior hR ht))).symm

lemma nativeLogDerivative_positiveReal_limit :
    Tendsto (fun t : ℝ => nativeLogDerivative (t : ℂ)) atTop (𝓝 (-1)) := by
  have h₀ : Tendsto (fun t : ℝ => 1 / (2 * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h := (tendsto_const_nhds (x := (-1 : ℂ))).sub
    (Complex.continuous_ofReal.tendsto 0 |>.comp h₀)
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_zero, sub_zero, nativeLogDerivative,
    Function.comp_def] using h

/-- The differentiated positive-real parameter is the difference derivative,
and has limit -C. -/
theorem stableNativeCandidate_positiveReal_derivative_difference_limit {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    Tendsto (fun t : ℝ => sqrt (t : ℂ) * exp (t : ℂ) *
      (deriv (stableNativeCandidate A) (t : ℂ) - deriv (actualNativeSolution s) (t : ℂ)))
      atTop (𝓝 (-C)) := by
  have h := (nativeLogDerivative_positiveReal_limit.mul
    (stableAmplitude_positiveReal_limit hR hD hh hp C A hfix)).add
      (stableAmplitude_positiveReal_deriv_limit hR hD hh hp C A ha hfix)
  simp only [neg_one_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop R] with t ht
  exact (stableNativeCandidate_derivative_difference_amplitude hR hh A ha
    (positiveReal_mem_stableInterior hR ht)).symm

lemma stableNativeCandidate_real_hasDerivAt {s : Side} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {t : ℝ} (ht : R < t) :
    HasDerivAt (fun u : ℝ => stableNativeCandidate A (u : ℂ))
      (deriv (stableNativeCandidate A) (t : ℂ)) t :=
  ((stableNativeCandidate_analytic hR hh A ha _ (positiveReal_mem_stableInterior hR ht))
    |>.differentiableAt.hasDerivAt).comp_ofReal

lemma stableNativeCandidate_real_second_hasDerivAt {s : Side} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {t : ℝ} (ht : R < t) :
    HasDerivAt (fun u : ℝ => deriv (stableNativeCandidate A) (u : ℂ))
      (deriv (deriv (stableNativeCandidate A)) (t : ℂ)) t :=
  (((stableNativeCandidate_analytic hR hh A ha).deriv _ (positiveReal_mem_stableInterior hR ht))
    |>.differentiableAt.hasDerivAt).comp_ofReal

lemma stableNativeCandidate_selected_limit {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) :
    Tendsto (fun t : ↥(Ici R) =>
      sqrt (selectedWedgePoint s hR t : ℂ) * exp (selectedWedgePoint s hR t : ℂ) *
        stableNativeCandidate A (selectedWedgePoint s hR t))
      (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) (𝓝 C) := by
  have hc : Continuous (fun z : WedgePoint s R => actualNativeSolution s z) :=
    hh.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have hselected := fixed_stableAmplitude_selected_limit hR hD hc hp C A hfix
  have ht : Tendsto (fun t : ↥(Ici R) => (t : ℝ))
      (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) atTop := tendsto_comap
  have hzero := (actualNativeSolution_selected_amplitude_zero s).comp ht
  have hsum := hzero.add hselected
  simp only [zero_add] at hsum
  apply hsum.congr'
  apply Eventually.of_forall
  intro t
  have he := stableNativeCandidate_difference_amplitude hR A (selectedWedgePoint s hR t).property
  rw [stableExtend_coe] at he
  change sqrt _ * exp _ * actualNativeSolution s _ + A _ =
    sqrt _ * exp _ * stableNativeCandidate A _
  rw [← he]
  dsimp only [selectedWedgePoint, Subtype.coe_mk]
  ring

/-- Every parameter C is realized by the genuine analytic nonlinear native
solution on an actual common-background wedge, with the original selected-ray
limit and both positive-real difference amplitudes. This does not classify
arbitrary NativeSmall solutions. -/
theorem exists_actual_nativeStableFamily (s : Side) (C : ℂ) :
    ∃ R : ℝ, ∃ hR : 0 < R, ∃ A : StableSpace s R,
      ‖A‖ ≤ 2 * ‖C‖ + 1 ∧
      (∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t) ∧
      AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R) ∧
      AnalyticOnNhd ℂ (stableNativeCandidate A) (stableInterior s R) ∧
      (∀ z ∈ stableInterior s R,
        deriv (deriv (stableNativeCandidate A)) z + deriv (stableNativeCandidate A) z / z -
          stableNativeCandidate A z - (stableNativeCandidate A z) ^ 2 / 2 -
          (392 / 625 : ℂ) / z ^ 4 = 0) ∧
      Tendsto (fun t : ℝ => sqrt (t : ℂ) * exp (t : ℂ) *
        (stableNativeCandidate A (t : ℂ) - actualNativeSolution s (t : ℂ))) atTop (𝓝 C) ∧
      Tendsto (fun t : ℝ => sqrt (t : ℂ) * exp (t : ℂ) *
        (deriv (stableNativeCandidate A) (t : ℂ) - deriv (actualNativeSolution s) (t : ℂ)))
        atTop (𝓝 (-C)) ∧
      Tendsto (fun t : ↥(Ici R) =>
        sqrt (selectedWedgePoint s hR t : ℂ) * exp (selectedWedgePoint s hR t : ℂ) *
          stableNativeCandidate A (selectedWedgePoint s hR t))
        (comap (fun t : ↥(Ici R) => (t : ℝ)) atTop) (𝓝 C) := by
  obtain ⟨R, D, hR, hD, hh, hp, _, A, hA, hfix, ha⟩ :=
    exists_actual_analytic_stableAmplitude s C
  exact ⟨R, hR, A, hA, hfix, ha, stableNativeCandidate_analytic hR hh A ha,
    fun _ hz => stableNativeCandidate_ode hR hD hh hp C A ha hfix hz,
    stableNativeCandidate_positiveReal_difference_limit hR hD hh hp C A hfix,
    stableNativeCandidate_positiveReal_derivative_difference_limit hR hD hh hp C A ha hfix,
    stableNativeCandidate_selected_limit hR hD hh hp C A hfix⟩

end WP.Analysis.PainleveSectorStable
