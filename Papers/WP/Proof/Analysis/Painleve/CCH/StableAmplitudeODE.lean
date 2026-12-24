/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableWeightedIntegral

/-! Finite integration by parts and Weierstrass give the genuine amplitude ODE. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction

def stableExpWeight (t : ℝ) : ℂ := (Real.exp (-2 * t) : ℂ)

lemma continuous_stableExpWeight : Continuous stableExpWeight := by
  unfold stableExpWeight
  fun_prop

lemma stableExpWeight_norm_le {t : ℝ} (ht : 0 ≤ t) : ‖stableExpWeight t‖ ≤ 1 := by
  rw [stableExpWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith)

lemma stableGreenWeight_norm_le {t : ℝ} (ht : 0 ≤ t) :
    ‖(stableGreenWeight t : ℂ)‖ ≤ 1 := by
  have hk : 0 ≤ stableGreenWeight t := greenKernel_nonneg ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
  exact (greenKernel_le_half t).trans (by norm_num)

lemma stableExpWeight_hasDerivAt (t : ℝ) :
    HasDerivAt stableExpWeight ((-2 : ℂ) * stableExpWeight t) t := by
  have h := (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).ofReal_comp
  convert h using 1
  · funext u
    simp only [stableExpWeight, id_eq]
  · simp only [stableExpWeight, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, id_eq, mul_one]
    ring

lemma stableGreenWeight_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ => (stableGreenWeight t : ℂ)) (1 * stableExpWeight t) t := by
  have h := (((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp)).div_const 2).ofReal_comp
  convert h using 1
  · funext u
    simp only [stableGreenWeight, id_eq, Pi.sub_apply]
  · simp only [stableExpWeight, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_zero, id_eq, mul_one]
    ring

lemma horizontalTruncation_hasDerivAt {U : Set ℂ} (hU : IsOpen U)
    (hshift : ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) ∈ U)
    {k : ℝ → ℂ} (hk : Continuous k) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (horizontalTruncation k F T)
      (horizontalTruncation k (deriv F) T z) z := by
  let W : ℂ × ℝ → ℂ := fun p => p.1 + ((T * p.2 : ℝ) : ℂ)
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hWmem : MapsTo W (U ×ˢ Icc (0 : ℝ) 1) U := by
    intro p hp
    exact hshift p.1 hp.1 (T * p.2) (mul_nonneg hT hp.2.1)
  let G : ℂ → ℝ → ℂ := fun z u => k (T * u) * F (z + ((T * u : ℝ) : ℂ))
  let G' : ℂ → ℝ → ℂ := fun z u => k (T * u) * deriv F (z + ((T * u : ℝ) : ℂ))
  have hG : ContinuousOn (fun p : ℂ × ℝ => G p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1) :=
    (hk.comp (by fun_prop)).continuousOn.mul (hF.continuousOn.comp hW.continuousOn hWmem)
  have hG' : ContinuousOn (fun p : ℂ × ℝ => G' p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1) :=
    (hk.comp (by fun_prop)).continuousOn.mul
      (hF.deriv.continuousOn.comp hW.continuousOn hWmem)
  have hd (w : ℂ) (hw : w ∈ U) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun v => G v u) (G' w u) w := by
    have hmem := hWmem (x := (w, u)) ⟨hw, hu⟩
    have hf := (hF _ hmem).differentiableAt.hasDerivAt.comp w
      ((hasDerivAt_id w).add_const ((T * u : ℝ) : ℂ))
    simpa only [Function.comp_def, id_eq, mul_one, W, G, G'] using hf.const_mul (k (T * u))
  have hi₀ := hasDerivAt_unitInterval_integral_of_continuousOn hU hG hG' hd hz
  have hi := hi₀.const_mul (T : ℂ)
  convert hi using 1
  · funext w
    exact horizontalTruncation_rescale k F T w
  · exact horizontalTruncation_rescale k (deriv F) T z

lemma horizontalTruncation_integrationByParts {U : Set ℂ}
    (hshift : ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t → z + (t : ℂ) ∈ U)
    {k k' : ℝ → ℂ} (hk : Continuous k) (hk' : Continuous k')
    (hd : ∀ t : ℝ, HasDerivAt k (k' t) t)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z ∈ U) :
    horizontalTruncation k (deriv F) T z = k T * F (z + (T : ℂ)) - k 0 * F z -
      horizontalTruncation k' F T z := by
  have hmap : MapsTo (fun t : ℝ => z + (t : ℂ)) (Icc 0 T) U :=
    fun _ ht => hshift z hz _ ht.1
  have hfc : ContinuousOn (fun t : ℝ => F (z + (t : ℂ))) (Icc 0 T) :=
    hF.continuousOn.comp (by fun_prop) hmap
  have hfd : ContinuousOn (fun t : ℝ => deriv F (z + (t : ℂ))) (Icc 0 T) :=
    hF.deriv.continuousOn.comp (by fun_prop) hmap
  have hfderiv (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun t : ℝ => F (z + (t : ℂ))) (deriv F (z + (t : ℂ))) t := by
    have h := (hF _ (hmap ht)).differentiableAt.hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_add z)
    simpa only [Function.comp_def, id_eq, mul_one] using h.comp_ofReal
  have hprod (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t : ℝ => k t * F (z + (t : ℂ)))
        (k' t * F (z + (t : ℂ)) + k t * deriv F (z + (t : ℂ))) t :=
    (hd t).mul (hfderiv t (by simpa only [uIcc_of_le hT] using ht))
  have hi₁ : IntervalIntegrable (fun t : ℝ => k' t * F (z + (t : ℂ))) volume 0 T :=
    (hk'.continuousOn.mul hfc).intervalIntegrable_of_Icc hT
  have hi₂ : IntervalIntegrable (fun t : ℝ => k t * deriv F (z + (t : ℂ))) volume 0 T :=
    (hk.continuousOn.mul hfd).intervalIntegrable_of_Icc hT
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi₁.add hi₂)
  rw [intervalIntegral.integral_add hi₁ hi₂] at hi
  simp only [Complex.ofReal_zero, add_zero] at hi
  unfold horizontalTruncation
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact hi

lemma stableMajorant_tendsto_zero (D M R : ℝ) :
    Tendsto (fun n : ℕ => stableMajorant D M R n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => R + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hi := ((tendsto_inv_atTop_zero.comp hr).pow 2).const_mul (2 * D * M)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (M ^ 2 / (4 * Real.sqrt R))
  have h := hi.add he
  simpa [stableMajorant, inv_pow, div_eq_mul_inv] using h

lemma stableForcing_horizontal_tendsto_zero {s : Side} {R D : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D)
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) {z : ℂ} (hz : z ∈ stableWedge s R) :
    Tendsto (fun n : ℕ => stableForcingExtend A (z + (n : ℂ))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (stableMajorant_tendsto_zero D ‖A‖ R).const_mul 2
  apply squeeze_zero (fun n => norm_nonneg _) _ (by simpa using h)
  intro n
  exact unweightedForcing_bound hR hD hp A hz (Nat.cast_nonneg n)

lemma horizontalTruncation_const_mul (c : ℂ) (k : ℝ → ℂ) (F : ℂ → ℂ) (T : ℝ) (z : ℂ) :
    horizontalTruncation (fun t => c * k t) F T z =
      c * horizontalTruncation k F T z := by
  unfold horizontalTruncation
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

lemma weightedHorizontalIntegral_deriv_eq {s : Side} {R D K : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace s R) (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    {k : ℝ → ℂ} (hk : Continuous k) (hkbound : ∀ t : ℝ, 0 ≤ t → ‖k t‖ ≤ K)
    (c : ℂ) (hkd : ∀ t : ℝ, HasDerivAt k (c * stableExpWeight t) t)
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    deriv (weightedHorizontalIntegral k (stableForcingExtend A)) z =
      -k 0 * stableForcingExtend A z -
        c * weightedHorizontalIntegral stableExpWeight (stableForcingExtend A) z := by
  have hF := stableForcingExtend_analytic hR hh A ha
  have hzk := stableInterior_subset s R hz
  have hfinite (n : ℕ) : deriv (horizontalTruncation k (stableForcingExtend A) n) z =
      k n * stableForcingExtend A (z + (n : ℂ)) - k 0 * stableForcingExtend A z -
        c * horizontalTruncation stableExpWeight (stableForcingExtend A) n z := by
    rw [(horizontalTruncation_hasDerivAt (stableInterior_isOpen s R)
      (fun _ hw _ ht => stableInterior_horizontal hw ht) hk hF
      (Nat.cast_nonneg n) hz).deriv]
    rw [horizontalTruncation_integrationByParts
      (k' := fun t => c * stableExpWeight t)
      (fun _ hw _ ht => stableInterior_horizontal hw ht) hk
      (continuous_const.mul continuous_stableExpWeight) hkd hF (Nat.cast_nonneg n) hz,
      horizontalTruncation_const_mul]
    simp only [Complex.ofReal_natCast]
  have hFzero := stableForcing_horizontal_tendsto_zero hR hD hp A hzk
  have hbound : Tendsto (fun n : ℕ => k n * stableForcingExtend A (z + (n : ℂ)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl := (tendsto_zero_iff_norm_tendsto_zero.mp hFzero).const_mul K
    apply squeeze_zero (fun n => norm_nonneg _) _ (by simpa using hl)
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hkbound n (Nat.cast_nonneg n)) (norm_nonneg _)
  have hExpInt := weightedForcing_integrable hR hD (by norm_num : (0 : ℝ) ≤ 1)
    hh hp A continuous_stableExpWeight (fun _ ht => stableExpWeight_norm_le ht) hzk
  have hExpLim := intervalIntegral_tendsto_integral_Ioi 0 hExpInt
    tendsto_natCast_atTop_atTop
  have hlim := (hbound.sub (tendsto_const_nhds (x := k 0 * stableForcingExtend A z))).sub
    (hExpLim.const_mul c)
  have hlim' : Tendsto (fun n : ℕ =>
      deriv (horizontalTruncation k (stableForcingExtend A) n) z) atTop
      (𝓝 (-k 0 * stableForcingExtend A z -
        c * weightedHorizontalIntegral stableExpWeight (stableForcingExtend A) z)) := by
    have hlim₀ : Tendsto (fun n : ℕ =>
        k n * stableForcingExtend A (z + (n : ℂ)) - k 0 * stableForcingExtend A z -
          c * horizontalTruncation stableExpWeight (stableForcingExtend A) n z)
        atTop (𝓝 (-k 0 * stableForcingExtend A z -
          c * weightedHorizontalIntegral stableExpWeight (stableForcingExtend A) z)) := by
      simpa only [zero_sub, neg_mul, weightedHorizontalIntegral, horizontalTruncation] using hlim
    apply hlim₀.congr'
    exact Eventually.of_forall (fun n => (hfinite n).symm)
  exact tendsto_nhds_unique
    (weightedHorizontalTruncation_deriv_tendsto hR hD hK hh hp A ha hk hkbound hz) hlim'

lemma stableExpWeight_zero : stableExpWeight 0 = 1 := by simp [stableExpWeight]

lemma stableGreenWeight_zero : (stableGreenWeight 0 : ℂ) = 0 := by
  simp [stableGreenWeight]

lemma stableAmplitude_hasDerivAt {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    HasDerivAt (stableExtend A)
      (-weightedHorizontalIntegral stableExpWeight (stableForcingExtend A) z) z := by
  let g : ℝ → ℂ := fun t => (stableGreenWeight t : ℂ)
  let I := weightedHorizontalIntegral g (stableForcingExtend A)
  have hI : AnalyticOnNhd ℂ I (stableInterior s R) :=
    weightedHorizontalIntegral_analytic hR hD (by norm_num : (0 : ℝ) ≤ 1)
      hh hp A ha continuous_stableGreenWeight (fun _ ht => stableGreenWeight_norm_le ht)
  have hId := weightedHorizontalIntegral_deriv_eq hR hD (by norm_num : (0 : ℝ) ≤ 1)
    hh hp A ha continuous_stableGreenWeight (fun _ ht => stableGreenWeight_norm_le ht)
    1 stableGreenWeight_hasDerivAt hz
  simp only [stableGreenWeight_zero, neg_zero, zero_mul, one_mul, zero_sub] at hId
  have he : stableExtend A =ᶠ[𝓝 z] fun w : ℂ => C + I w := by
    filter_upwards [(stableInterior_isOpen s R).mem_nhds hz] with w hw
    have hq := stableInterior_subset s R hw
    rw [stableExtend_eq_of_mem _ hq, hfix]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact stableKernel_eq_forcing A ⟨w, hq⟩ ht.le
  have hd := ((hI z hz).differentiableAt.hasDerivAt.const_add C).congr_of_eventuallyEq he
  rw [hId] at hd
  exact hd

lemma stableAmplitude_deriv_eq {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    deriv (stableExtend A) z =
      -weightedHorizontalIntegral stableExpWeight (stableForcingExtend A) z :=
  (stableAmplitude_hasDerivAt hR hD hh hp C A ha hfix hz).deriv

/-- The actual fixed integral differentiates to its genuine nonlinear amplitude
equation. No derivative of the forcing was assumed integrable at infinity. -/
theorem stableAmplitude_ode {s : Side} {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (hp : ∀ z : WedgePoint s R, ‖stableLinearPotential s z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (C : ℂ) (A : StableSpace s R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R))
    (hfix : ∀ z, A z = C + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    {z : ℂ} (hz : z ∈ stableInterior s R) :
    deriv (deriv (stableExtend A)) z - 2 * deriv (stableExtend A) z =
      stableForcingExtend A z := by
  let V := weightedHorizontalIntegral stableExpWeight (stableForcingExtend A)
  have hV : AnalyticOnNhd ℂ V (stableInterior s R) :=
    weightedHorizontalIntegral_analytic hR hD (by norm_num : (0 : ℝ) ≤ 1)
      hh hp A ha continuous_stableExpWeight (fun _ ht => stableExpWeight_norm_le ht)
  have hVd := weightedHorizontalIntegral_deriv_eq hR hD (by norm_num : (0 : ℝ) ≤ 1)
    hh hp A ha continuous_stableExpWeight (fun _ ht => stableExpWeight_norm_le ht)
    (-2) stableExpWeight_hasDerivAt hz
  rw [stableExpWeight_zero, neg_one_mul] at hVd
  have he : deriv (stableExtend A) =ᶠ[𝓝 z] fun w : ℂ => -V w := by
    filter_upwards [(stableInterior_isOpen s R).mem_nhds hz] with w hw
    exact stableAmplitude_deriv_eq hR hD hh hp C A ha hfix hw
  rw [he.deriv_eq]
  change deriv (-V) z - 2 * deriv (stableExtend A) z = _
  rw [((hV z hz).differentiableAt.hasDerivAt.neg).deriv,
    stableAmplitude_deriv_eq hR hD hh hp C A ha hfix hz]
  change -deriv V z - 2 * (-V z) = stableForcingExtend A z
  change deriv V z = -stableForcingExtend A z - (-2) * V z at hVd
  rw [hVd]
  ring

end WP.Analysis.PainleveSectorStable
