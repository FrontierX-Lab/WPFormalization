import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.NativeMovingTrialCount
import Papers.WP.Proof.Spectral.Scalar.EdgeRadiusNumerical
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Numerical limits used in (K.17)–(K.18) for any bounded retained family,
with the combined physical cutoff area from the actual graph construction. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open Real Filter Finset WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelModes
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.CriticalMovingNumerics
open scoped _root_.Topology

/-- The norm loss from centering a bounded family is `o(c^2)` at the exact
radius (K.17), for logarithmically growing waists and any linearly growing ambient volume. -/
theorem moving_funnel_support_ratio_over_c_sq_of_log_waists_tendsto
    (n m : ℕ → ℕ) (s : ∀ g, Fin (m g) → Waist) (A : ℕ → ℝ)
    (N : ℕ) (S B : ℝ) (hS : 0 ≤ S) (hB : 0 < B)
    (hN : ∀ᶠ g in atTop, m g ≤ N)
    (hs : ∀ᶠ g in atTop, ∀ i, (s g i).val ≤ S * log g)
    (hA : ∀ᶠ g in atTop, B * g ≤ A g)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*log g) atTop atTop) :
    Tendsto (fun g => sqrt (movingFunnelSupportArea (s g) g (cuspScale g (n g)) / A g) /
      (cuspScale g (n g))^2) atTop (𝓝 0) := by
  let C : ℝ := 4 * N * (2*Real.pi + S)
  let L (g : ℕ) := log (g : ℝ)
  have hBase : 0 ≤ 2*Real.pi+S := by linarith [pi_pos]
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hBase
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hRadius := (edge_radius_numerical_proved n hc hlog).1
  have hUpper : ∀ᶠ g in atTop,
      sqrt (movingFunnelSupportArea (s g) g (cuspScale g (n g)) / A g) / (cuspScale g (n g))^2 ≤
        sqrt (C/B) * (L g ^ 2 * exp (-(1/4)*L g)) := by
    filter_upwards [hN, hs, hA, hL.eventually (eventually_ge_atTop 1),
      hlog.eventually (eventually_ge_atTop 1), hRadius.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      eventually_gt_atTop (0 : ℕ)] with g hN hs hA hOne hgc hRad hg
    have hLg : 0 < L g := zero_lt_one.trans_le hOne
    let c := cuspScale g (n g)
    let r := edgeRadius g c + edgeTransition c
    have hc : 0 < c := by
      by_contra! h
      have hn := mul_nonpos_of_nonpos_of_nonneg h hLg.le
      linarith only [hn,hgc]
    have hG : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
    have hAg : 0 < A g := (mul_pos hB hG).trans_le hA
    have hr : 0 ≤ r := (add_nonneg
      (div_nonneg (by linarith [sqrt_nonneg (c*log g)]) hc.le) (inv_nonneg.mpr hc.le))
    have hrL : r ≤ L g / 4 := by
      have h := (div_lt_iff₀ hLg).mp hRad
      change r + 1 < 1/4 * L g at h
      linarith
    let E := exp (L g/4)
    have hE : 1 ≤ E := one_le_exp (div_nonneg hLg.le (by norm_num))
    have hSinh : sinh r ≤ E := by
      calc
        sinh r ≤ exp r := by rw [sinh_eq]; linarith [exp_pos r, exp_pos (-r)]
        _ ≤ E := exp_le_exp.mpr hrL
    have hSE : 0 ≤ S*L g := mul_nonneg hS hLg.le
    have hLE : L g ≤ 4 * E := by
      dsimp only [E]
      linarith only [add_one_le_exp (L g/4)]
    have hsum : movingFunnelSupportArea (s g) g c ≤ C * exp (L g/2) := by
      unfold movingFunnelSupportArea
      calc
        _ ≤ ∑ _ : Fin (m g), ((2*Real.pi+S)*L g)*E := by
          apply sum_le_sum
          intro i _
          have ha := mul_le_mul (hs i) hSinh (sinh_nonneg_iff.mpr hr) hSE
          have hb := le_mul_of_one_le_right (show 0 ≤ 2*Real.pi from mul_nonneg (by norm_num) pi_pos.le)
            (one_le_mul_of_one_le_of_one_le hOne hE)
          change 2*Real.pi + (s g i).val * sinh r ≤ ((2*Real.pi+S)*L g)*E
          linarith only [ha,hb]
        _ = (m g : ℝ)*(((2*Real.pi+S)*L g)*E) := by simp
        _ ≤ (N : ℝ)*(((2*Real.pi+S)*L g)*E) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN)
            (mul_nonneg (mul_nonneg hBase hLg.le) (exp_nonneg _))
        _ ≤ (N : ℝ)*(((2*Real.pi+S)*(4*E))*E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLE hBase) (exp_nonneg _)) (Nat.cast_nonneg _)
        _ = C * exp (L g/2) := by
          have hEE : E * E = exp (L g/2) := by dsimp only [E]; rw [← exp_add]; ring_nf
          rw [← hEE]
          dsimp only [C]
          ring
    have hdiv : movingFunnelSupportArea (s g) g c / A g ≤ (C/B) * exp (-(1/2)*L g) := by
      calc
        _ ≤ C * exp (L g/2) / A g := div_le_div_of_nonneg_right hsum hAg.le
        _ ≤ C * exp (L g/2) / (B * g) :=
          div_le_div_of_nonneg_left (mul_nonneg hC (exp_nonneg _)) (mul_pos hB hG) hA
        _ = _ := by
          rw [show (g : ℝ) = exp (L g) from (exp_log hG).symm]
          calc
            _ = C / B * (exp (L g/2) / exp (L g)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
            _ = _ := by rw [← exp_sub]; ring_nf
    have hRoot : sqrt (movingFunnelSupportArea (s g) g c / A g) ≤ sqrt (C/B) * exp (-(1/4)*L g) := by
      apply (sqrt_le_sqrt hdiv).trans_eq
      have hExpRoot : sqrt (exp (-(1/2)*L g)) = exp (-(1/4)*L g) := by
        rw [sqrt_eq_rpow, ← exp_mul]
        ring_nf
      rw [sqrt_mul (div_nonneg hC hB.le), hExpRoot]
    have hC2 : 1 ≤ c^2 * L g ^ 2 := by
      rw [← mul_pow]
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hgc 2
    have hPos := mul_nonneg (sqrt_nonneg (C/B)) (exp_nonneg (-(1/4)*L g))
    calc
      _ ≤ (sqrt (C/B) * exp (-(1/4)*L g)) / c^2 := div_le_div_of_nonneg_right hRoot (sq_nonneg c)
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hC2 hPos])
  have hzero : Tendsto (fun g => sqrt (C/B) * (L g ^ 2 * exp (-(1/4)*L g))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/4) (by norm_num)).comp hL
    have hpow (x : ℝ) : x ^ (2:ℝ) = x ^ (2:ℕ) := by
      simpa only [Nat.cast_ofNat] using rpow_natCast x 2
    simpa only [Function.comp_def, hpow, mul_zero] using h.const_mul (sqrt (C/B))
  exact squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (sqrt_nonneg _) (sq_nonneg _)) hUpper hzero

private theorem moving_funnel_error_tendsto (n : ℕ → ℕ)
    (hlog : Tendsto (fun g => cuspScale g (n g)*log g) atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    Tendsto (fun g => exp (-d*(2+sqrt (cuspScale g (n g)*log g)))) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  have hs := tendsto_sqrt_atTop.comp hlog
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [hs.eventually (eventually_ge_atTop (-(b/d)))] with g hg
  have hm := mul_le_mul_of_nonneg_left hg hd.le
  rw [mul_neg, mul_div_cancel₀ b hd.ne'] at hm
  dsimp only [Function.comp_apply] at hm ⊢
  linarith

/-- All quantitative premises of the deterministic (K.18) count eventually
hold in regime (16.3) for a bounded original family of logarithmically growing waists. -/
theorem moving_funnel_count_scales_of_log_waists_eventually
    (n m : ℕ → ℕ) (s : ∀ g, Fin (m g) → Waist) (A : ℕ → ℝ)
    (N : ℕ) (S B : ℝ) (hS : 0 ≤ S) (hB : 0 < B)
    (hN : ∀ᶠ g in atTop, m g ≤ N)
    (hs : ∀ᶠ g in atTop, ∀ i, (s g i).val ≤ S * log g)
    (hA : ∀ᶠ g in atTop, B * g ≤ A g)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*log g) atTop atTop)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∀ᶠ g in atTop,
      let c := cuspScale g (n g)
      let t := 1/4-a*c^2
      let v := sqrt (movingFunnelSupportArea (s g) g c / A g)
      0 < c ∧ 0 < t ∧
      exp (-2 * sqrt (a+η) * (2+sqrt (c*log g))) ≤ 3/4 ∧
      (4 * sqrt 40 * uniformFunnelCutoffConstant) * exp (-sqrt (a+η)*(2+sqrt (c*log g))) ≤ η/4 ∧
      v < 1 ∧ 2*t*v ≤ η/2*c^2 := by
  dsimp only
  have hAη := sqrt_pos.2 (add_pos ha hη)
  have hE₁ := moving_funnel_error_tendsto n hlog (2*sqrt (a+η)) (mul_pos (by norm_num) hAη)
  have hE₂ := (moving_funnel_error_tendsto n hlog (sqrt (a+η)) hAη).const_mul
    (4 * sqrt 40 * uniformFunnelCutoffConstant)
  rw [mul_zero] at hE₂
  have hScale := moving_funnel_support_ratio_over_c_sq_of_log_waists_tendsto n m s A N S B hS hB hN hs hA hc hlog
  have hLog : Tendsto (fun g : ℕ => log (g : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT := (hc.pow 2).const_mul a
  rw [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hT
  filter_upwards [hE₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 3/4)),
    hE₂.eventually (gt_mem_nhds (div_pos hη (by norm_num : 0 < (4:ℝ)))),
    hScale.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),
    hScale.eventually (gt_mem_nhds hη),
    hc.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),
    hT.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hlog.eventually (eventually_ge_atTop 1), hLog.eventually (eventually_gt_atTop 0)]
    with g hE₁ hE₂ hScale₁ hScale₂ hc₁ hT hgc hLog
  let c := cuspScale g (n g)
  let v := sqrt (movingFunnelSupportArea (s g) g c / A g)
  have hc : 0 < c := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hLog.le
    linarith only [hn,hgc]
  have hc2 : 0 < c^2 := sq_pos_of_pos hc
  have hc2' : c^2 < 1 := by nlinarith only [mul_pos (sub_pos.mpr hc₁) (by linarith only [hc] : 0<c+1)]
  have hV₁ : v < 1 := ((div_lt_iff₀ hc2).mp hScale₁).trans_le (by simpa only [one_mul] using hc2'.le)
  have hV₂ : v ≤ η*c^2 := (div_le_iff₀ hc2).mp hScale₂.le
  have ht : 0 < 1/4-a*c^2 := sub_pos.mpr hT
  have ht' : 2*(1/4-a*c^2) ≤ 1/2 := by linarith [mul_nonneg ha.le hc2.le]
  refine ⟨hc,ht,?_,hE₂.le,hV₁,?_⟩
  · simpa only [neg_mul] using hE₁.le
  · calc
      _ ≤ (1/2)*v := mul_le_mul_of_nonneg_right ht' (sqrt_nonneg _)
      _ ≤ (1/2)*(η*c^2) := mul_le_mul_of_nonneg_left hV₂ (by norm_num)
      _ = _ := by ring

private theorem eventually_one_le_log_genus : ∀ᶠ g : ℕ in atTop, 1 ≤ log (g : ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)

/-- A fixed waist cap is a special case of the logarithmic estimate. -/
theorem moving_funnel_support_ratio_over_c_sq_tendsto
    (n m : ℕ → ℕ) (s : ∀ g, Fin (m g) → Waist) (A : ℕ → ℝ)
    (N : ℕ) (S B : ℝ) (hS : 0 ≤ S) (hB : 0 < B)
    (hN : ∀ᶠ g in atTop, m g ≤ N)
    (hs : ∀ᶠ g in atTop, ∀ i, (s g i).val ≤ S)
    (hA : ∀ᶠ g in atTop, B * g ≤ A g)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*log g) atTop atTop) :
    Tendsto (fun g => sqrt (movingFunnelSupportArea (s g) g (cuspScale g (n g)) / A g) /
      (cuspScale g (n g))^2) atTop (𝓝 0) := by
  apply moving_funnel_support_ratio_over_c_sq_of_log_waists_tendsto n m s A N S B hS hB hN _ hA hc hlog
  filter_upwards [hs,eventually_one_le_log_genus] with g hg hL
  exact fun i => (hg i).trans (le_mul_of_one_le_right hS hL)

/-- The same deterministic premises for a bounded family with a fixed cap. -/
theorem moving_funnel_count_scales_eventually
    (n m : ℕ → ℕ) (s : ∀ g, Fin (m g) → Waist) (A : ℕ → ℝ)
    (N : ℕ) (S B : ℝ) (hS : 0 ≤ S) (hB : 0 < B)
    (hN : ∀ᶠ g in atTop, m g ≤ N)
    (hs : ∀ᶠ g in atTop, ∀ i, (s g i).val ≤ S)
    (hA : ∀ᶠ g in atTop, B * g ≤ A g)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*log g) atTop atTop)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∀ᶠ g in atTop,
      let c := cuspScale g (n g)
      let t := 1/4-a*c^2
      let v := sqrt (movingFunnelSupportArea (s g) g c / A g)
      0 < c ∧ 0 < t ∧
      exp (-2 * sqrt (a+η) * (2+sqrt (c*log g))) ≤ 3/4 ∧
      (4 * sqrt 40 * uniformFunnelCutoffConstant) * exp (-sqrt (a+η)*(2+sqrt (c*log g))) ≤ η/4 ∧
      v < 1 ∧ 2*t*v ≤ η/2*c^2 := by
  apply moving_funnel_count_scales_of_log_waists_eventually n m s A N S B hS hB hN _ hA hc hlog a η ha hη
  filter_upwards [hs,eventually_one_le_log_genus] with g hg hL
  exact fun i => (hg i).trans (le_mul_of_one_le_right hS hL)

end WP.V5.Stage1.LiteralCutTransplant
