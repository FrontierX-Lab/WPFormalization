import Papers.WP.Proof.Volumes.FixedGenusTwoCriticalCorrection
import Papers.WP.Proof.Volumes.FixedGenusPoleRemainder
import Papers.WP.Proof.Volumes.FixedGenusCriticalGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusPrimitiveData
import Papers.WP.Proof.Volumes.FixedGenusNormalization

/-! The first two distinct decay orders for the original genus-two cusp volumes. -/

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace WP.FixedGenus
open WP.Analysis WP.External WP.Task2.CoefficientsWindows
universe u v

private def genusTwoRemainder (d : CriticalFoldData) (P : PsiTheory) (z : ℂ) : ℂ :=
  Phi P 2 z - criticalAmplitude d P 2 0 0 * principalPole 5 z -
    deriv (criticalAmplitude d P 2 0) 0 * principalPole 4 z

private lemma genusTwoRemainder_analytic (d : CriticalFoldData) (P : PsiTheory)
    (z : ℂ) (hz : ‖z‖ < xCritical) : AnalyticAt ℂ (genusTwoRemainder d P) z :=
  ((Phi_analyticAt_open_disk P 2 z hz).sub
    (analyticAt_const.mul (principalPole_analytic 5 z hz))).sub
      (analyticAt_const.mul (principalPole_analytic 4 z hz))

private lemma continuousOn_sub_poles {K : Set ℂ} {N Y U P₅ P₄ : ℂ → ℂ} {a b : ℂ}
    (hN : Continuous N) (hY : ContinuousOn Y K) (hU : ContinuousOn U K)
    (hn : ∀ z ∈ K, U z ≠ 0) (h₅ : ContinuousOn P₅ K) (h₄ : ContinuousOn P₄ K) :
    ContinuousOn (fun z => N (Y z) / (U z)^5 - a * P₅ z - b * P₄ z) K := by
  have hQ : ContinuousOn (fun z => N (Y z) / (U z)^5) K :=
    (hN.comp_continuousOn hY).div (hU.pow 5) (fun z hz => pow_ne_zero _ (hn z hz))
  exact (hQ.sub (continuousOn_const.mul h₅)).sub (continuousOn_const.mul h₄)

private lemma genusTwoRemainder_bounded_away (d : CriticalFoldData) (P : PsiTheory)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < xCritical →
      η ≤ ‖z - (xCritical : ℂ)‖ → ‖genusTwoRemainder d P z‖ ≤ C := by
  let K : Set ℂ := Metric.closedBall 0 xCritical ∩ {z | η ≤ ‖z - (xCritical : ℂ)‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) xCritical).inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))
  let Y := PositiveConvolution.closedPlanarInverse P
  have hY : ContinuousOn Y K := (PositiveConvolution.closedPlanarInverse_continuousOn P).mono inter_subset_left
  have hz_ne (z : ℂ) (hz : z ∈ K) : z ≠ (xCritical : ℂ) := by
    intro he
    have hh := hz.2
    change η ≤ ‖z - (xCritical : ℂ)‖ at hh
    rw [he, sub_self, norm_zero] at hh
    linarith
  have hU : ContinuousOn (fun z => deriv X (Y z)) K := X_differentiable.deriv.continuous.comp_continuousOn hY
  have hUne (z : ℂ) (hz : z ∈ K) : deriv X (Y z) ≠ 0 :=
    derivX_ne_zero_of_norm_lt _ (PositiveConvolution.closedPlanarInverse_norm_lt P z
      (by simpa using hz.1) (hz_ne z hz))
  have hT : ContinuousOn (fun z => (criticalRootParameter z)⁻¹) K :=
    (criticalRootParameter_continuousOn_closed.mono inter_subset_left).inv₀
      (fun z hz => criticalRootParameter_ne_zero_of_ne z (hz_ne z hz))
  let f : ℂ → ℂ := fun z => numerator P 2 0 (Y z) / (deriv X (Y z))^5 -
    criticalAmplitude d P 2 0 0 * principalPole 5 z -
    deriv (criticalAmplitude d P 2 0) 0 * principalPole 4 z
  have hf : ContinuousOn f K := by
    have hN : Continuous (numerator P 2 0) :=
      continuous_iff_continuousAt.mpr fun z => (numerator_analytic P 2 0 z).continuousAt
    have hP₅ : ContinuousOn (principalPole 5) K := hT.pow 5
    have hP₄ : ContinuousOn (principalPole 4) K := hT.pow 4
    unfold f
    exact continuousOn_sub_poles hN hY hU hUne hP₅ hP₄
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz hnear => ?_⟩
  have hzK : z ∈ K := ⟨by simpa using hz.le, hnear⟩
  have h := hC z hzK
  have hnum := numerator_Phi_complex P 2 0 (by decide) z hz
  have hk : complexity 2 0 + dimension 2 0 = 5 := by decide
  rw [hk, iteratedDeriv_zero] at hnum
  have hquot : Phi P 2 z = numerator P 2 0 (Y z) / (deriv X (Y z))^5 := by
    dsimp [Y]
    rw [PositiveConvolution.closedPlanarInverse_eq_inside P z hz, hnum, mul_div_cancel_left₀]
    exact pow_ne_zero _ (PositiveConvolution.derivX_planarInverse_ne_zero P _ hz)
  have he : genusTwoRemainder d P z = f z := by dsimp [genusTwoRemainder, f]; rw [hquot]
  rw [he]
  exact h.trans (le_max_right _ _)

private lemma genusTwoRemainder_coefficient (d : CriticalFoldData) (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |realCoeff (genusTwoRemainder d P) n| * xCritical ^ n ≤
      C * ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
  let A := criticalAmplitude d P 2 0
  let a := deriv A 0
  let B : ℂ → ℂ := fun t => A t - A 0 - a * t
  have hA : AnalyticAt ℂ A 0 := criticalAmplitude_analytic d P 2 0
  have ha : AnalyticAt ℂ (fun t : ℂ => a * t) 0 := by fun_prop
  have hB : AnalyticAt ℂ B 0 := (hA.sub analyticAt_const).sub ha
  have hB0 : B 0 = 0 := by simp [B]
  have hB1 : deriv B 0 = 0 := by
    let U := fun t => A t - A 0
    have hU : AnalyticAt ℂ U 0 := hA.sub analyticAt_const
    have hdU : deriv U 0 = a := by
      dsimp only [U]
      rw [deriv_fun_sub hA.differentiableAt (differentiableAt_const _), deriv_const, sub_zero]
    change deriv (fun t => U t - a * t) 0 = 0
    rw [deriv_fun_sub hU.differentiableAt ha.differentiableAt, hdU,
      deriv_const_mul_field, deriv_id'']
    ring
  obtain ⟨E, hE, _, hfactor⟩ := complex_analytic_quadratic_factor B hB hB0 hB1
  have hlocal : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, ‖z‖ < xCritical →
      ‖z - (xCritical : ℂ)‖ < η → criticalRootParameter z ^ 5 * genusTwoRemainder d P z =
        B (criticalRootParameter z) := by
    obtain ⟨η, hη, he⟩ := marked_complex_puiseux d P 2 0 (by decide)
    refine ⟨η, hη, fun z hz hdist => ?_⟩
    let t := criticalRootParameter z
    have ht : t ≠ 0 := criticalRootParameter_ne_zero z hz
    have he' : t^5 * Phi P 2 z = A t := by
      simpa only [show complexity 2 0 + dimension 2 0 = 5 by decide, iteratedDeriv_zero]
        using he z hz hdist
    change t^5 * (Phi P 2 z - A 0 * t⁻¹^5 - a * t⁻¹^4) = A t - A 0 - a * t
    have hh₅ : t^5 * (A 0 * t⁻¹^5) = A 0 := by field_simp [ht]
    have hh₄ : t^5 * (a * t⁻¹^4) = a * t := by field_simp [ht]
    rw [mul_sub, mul_sub, he', hh₅, hh₄]
  have h := factored_critical_amplitude_coefficients (genusTwoRemainder d P) B E 5 2
    (by decide) (by norm_num) hE hfactor
    (fun z hz => genusTwoRemainder_analytic d P z (by simpa using hz)) hlocal
    (genusTwoRemainder_bounded_away d P)
  norm_num at h
  exact h

private lemma amplitude_deriv_real (d : CriticalFoldData) (P : PsiTheory) :
    deriv (criticalAmplitude d P 2 0) 0 =
      ((deriv (criticalAmplitude d P 2 0) 0).re : ℂ) := by
  rw [genusTwo_criticalAmplitude_derivative]
  have hCr : iteratedDeriv 3 X (y₀ : ℂ) = ((iteratedDeriv 3 X (y₀ : ℂ)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [iteratedDeriv_X_im_ofReal]
  rw [X_second_critical_value, hCr, d.D_deriv]
  have hcoeff : (5 / 3456 : ℂ) = ((5 / 3456 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [hcoeff]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma realCoeff_sub_real_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (c : ℝ) (n : ℕ) :
    realCoeff (fun z => f z - (c : ℂ) * g z) n =
      realCoeff f n - c * realCoeff g n := by
  have h := taylor_sub hf (analyticAt_const.mul hg : AnalyticAt ℂ (fun z => (c : ℂ) * g z) 0)
  have he : (fun z => (c : ℂ) * g z) = (fun _ : ℂ => (c : ℂ)) * g := rfl
  have h' := congrArg (fun s : PowerSeries ℂ => (PowerSeries.coeff n s).re) h
  rw [← he] at h'
  have hh : realCoeff (fun z => f z - (c : ℂ) * g z) n =
      realCoeff f n - realCoeff (fun z => (c : ℂ) * g z) n := by
    simpa only [taylor_coeff, map_sub, Complex.sub_re, realCoeff] using h'
  rw [hh, realCoeff_const_mul]

private lemma genusTwoRemainder_coeff_identity (d : CriticalFoldData) (P : PsiTheory) (n : ℕ) :
    realCoeff (genusTwoRemainder d P) n =
      realCoeff (Phi P 2) n -
        (criticalAmplitude d P 2 0 0).re * realCoeff (principalPole 5) n -
        (deriv (criticalAmplitude d P 2 0) 0).re * realCoeff (principalPole 4) n := by
  have hU := Phi_analyticAt_open_disk P 2 0 (by simpa using critical_x_pos)
  have h₅ := principalPole_analytic 5 0 (by simpa using critical_x_pos)
  have h₄ := principalPole_analytic 4 0 (by simpa using critical_x_pos)
  have hreal : criticalAmplitude d P 2 0 0 = ((criticalAmplitude d P 2 0 0).re : ℂ) := by
    rw [criticalAmplitude_zero, Complex.ofReal_re]
  have he : genusTwoRemainder d P = fun z =>
      (Phi P 2 z - ((criticalAmplitude d P 2 0 0).re : ℂ) * principalPole 5 z) -
        ((deriv (criticalAmplitude d P 2 0) 0).re : ℂ) * principalPole 4 z := by
    funext z
    unfold genusTwoRemainder
    nth_rw 1 [hreal]
    nth_rw 1 [amplitude_deriv_real d P]
  let F := fun z => Phi P 2 z - ((criticalAmplitude d P 2 0 0).re : ℂ) * principalPole 5 z
  have hF : AnalyticAt ℂ F 0 := hU.sub (analyticAt_const.mul h₅)
  rw [he]
  change realCoeff (fun z => F z - ((deriv (criticalAmplitude d P 2 0) 0).re : ℂ) *
    principalPole 4 z) n = _
  rw [realCoeff_sub_real_mul hF h₄]
  dsimp [F]
  rw [realCoeff_sub_real_mul hU h₅]

private lemma nat_succ_real_tendsto : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

private lemma scaled_principal_error_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 2 : ℝ) *
      (realCoeff (principalPole 5) n * xCritical ^ n / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) -
        (Real.Gamma (5 / 2))⁻¹)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := principalPole_five_normalized_error
  have ht := (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).comp
    nat_succ_real_tendsto
  have hv : Tendsto (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ht.const_mul C
  apply squeeze_zero_norm' _ hv
  filter_upwards [h] with n hn
  let w := (n : ℝ) + 1
  have hw : 0 < w := by dsimp [w]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.le _)]
  apply (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hw.le _)).trans_eq
  change w ^ (1 / 2 : ℝ) * (C / w) = C * w ^ (-(1 / 2) : ℝ)
  calc
    _ = C * (w ^ (1 / 2 : ℝ) / w ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_sub hw, show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring]

private lemma scaled_genusTwoRemainder_tendsto (d : CriticalFoldData) (P : PsiTheory) :
    Tendsto (fun n : ℕ => (realCoeff (genusTwoRemainder d P) n * xCritical ^ n) /
      ((n : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := genusTwoRemainder_coefficient d P
  have ht := (tendsto_rpow_neg_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp
    nat_succ_real_tendsto
  have hv : Tendsto (fun n : ℕ => C * (2 : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ))
      atTop (𝓝 0) := by simpa only [Function.comp_def, mul_zero] using ht.const_mul (C * 2 ^ (3 / 4 : ℝ))
  apply squeeze_zero_norm' _ hv
  apply Eventually.of_forall
  intro n
  let w := (n : ℝ) + 1
  have hw : 0 < w := by dsimp [w]; positivity
  have hX : 0 ≤ xCritical ^ n := pow_nonneg critical_x_pos.le _
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hX, abs_of_pos hw]
  apply (div_le_div_of_nonneg_right (h n) hw.le).trans
  have hn : (n : ℝ) + 2 ≤ 2 * w := by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he := Real.rpow_le_rpow (show 0 ≤ (n : ℝ) + 2 by positivity) hn
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) hw.le).trans_eq ?_
  calc
    _ = C * (2 : ℝ) ^ (3 / 4 : ℝ) * (w ^ (3 / 4 : ℝ) / w ^ (1 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hw.le, Real.rpow_one]
      ring
    _ = _ := by rw [← Real.rpow_sub hw, show (3 / 4 - 1 : ℝ) = -(1 / 4) by ring]

/-- The normalized genus-two cusp coefficients have a strictly positive
term of order `(n + 1)⁻¹ᐟ²` after the leading constant. -/
theorem genusTwo_cusp_half_order (P : PsiTheory) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 2 : ℝ) *
        (realCoeff (Phi P 2) n * xCritical ^ n / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) - B))
        atTop (𝓝 C) := by
  obtain ⟨d⟩ := exists_criticalFoldData
  let A := (criticalAmplitude d P 2 0 0).re
  let D := (deriv (criticalAmplitude d P 2 0) 0).re
  let L := A * (Real.Gamma (5 / 2))⁻¹
  have hA : 0 < A := criticalAmplitude_zero_pos d P 2 0 (by decide)
  have hD : 0 < D := genusTwo_criticalAmplitude_derivative_re_pos d P
  have hG : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨L, D, mul_pos hA (inv_pos.mpr hG), hD, ?_⟩
  have h₁ := scaled_principal_error_tendsto.const_mul A
  have h₂ := scaled_genusTwoRemainder_tendsto d P
  have hsum := (h₁.add h₂).add_const D
  simp only [mul_zero, zero_add] at hsum
  apply hsum.congr
  intro n
  let w := (n : ℝ) + 1
  have hw : 0 < w := by dsimp [w]; positivity
  have hp : w ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  have heq : w ^ (3 / 2 : ℝ) = w * w ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hw, Real.rpow_one]
  have hs : w ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  have h₄ := principalPole_four_exact n
  have herr := genusTwoRemainder_coeff_identity d P n
  change A * (w ^ (1 / 2 : ℝ) * (_ / w ^ (3 / 2 : ℝ) - (Real.Gamma (5 / 2))⁻¹)) +
      (realCoeff (genusTwoRemainder d P) n * xCritical ^ n) / w + D =
    w ^ (1 / 2 : ℝ) * (realCoeff (Phi P 2) n * xCritical ^ n / w ^ (3 / 2 : ℝ) - L)
  let u := realCoeff (Phi P 2) n * xCritical ^ n
  let v := realCoeff (principalPole 5) n * xCritical ^ n
  let j := (Real.Gamma (5 / 2))⁻¹
  let s := w ^ (1 / 2 : ℝ)
  have hrem : realCoeff (genusTwoRemainder d P) n * xCritical ^ n = u - A * v - D * w := by
    change _ = realCoeff (Phi P 2) n * xCritical ^ n -
      (criticalAmplitude d P 2 0 0).re * (realCoeff (principalPole 5) n * xCritical ^ n) -
      (deriv (criticalAmplitude d P 2 0) 0).re * w
    rw [herr]
    calc
      _ = realCoeff (Phi P 2) n * xCritical ^ n -
        (criticalAmplitude d P 2 0 0).re * (realCoeff (principalPole 5) n * xCritical ^ n) -
        (deriv (criticalAmplitude d P 2 0) 0).re * (realCoeff (principalPole 4) n * xCritical ^ n) := by
          ring
      _ = _ := by rw [h₄]
  rw [hrem, heq]
  change A * (s * (v / (w * s) - j)) + (u - A * v - D * w) / w + D =
    s * (u / (w * s) - A * j)
  have ha (u v w s A D j : ℝ) (hw : w ≠ 0) (hs : s ≠ 0) :
      A * (s * (v / (w * s) - j)) + (u - A * v - D * w) / w + D =
        s * (u / (w * s) - A * j) := by field_simp <;> ring
  exact ha u v w s A D j hw.ne' hs

private lemma genusTwo_cusp_ratio_eq (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P) (n : ℕ) :
    cuspVolume G 2 n / fixedGenusCuspScale 2 n =
      realCoeff (Phi P 2) n * xCritical ^ n / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  have hs : Stable 2 n := by unfold Stable; omega
  have hc := derivative_coefficient_volume P 2 0 n
  simp only [iteratedDeriv_zero, Nat.add_zero] at hc
  rw [hc, Geometry.cuspVolume_eq_volumeModel P G 2 n hs]
  unfold fixedGenusCuspScale
  norm_num only [Nat.cast_ofNat]
  have hx : xCritical ^ n ≠ 0 := pow_ne_zero _ critical_x_pos.ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (2 * Real.pi ^ 2) ^ dimension 2 n ≠ 0 := by positivity
  have hw : (((n : ℝ) + 1) ^ (3 / 2 : ℝ)) ≠ 0 := Real.rpow_pos_of_pos (by positivity) _ |>.ne'
  norm_num only [show (5 * ((2 : ℕ) : ℝ) - 7) / 2 = 3 / 2 by norm_num]
  simp only [Real.rpow_eq_pow]
  field_simp [hx, hf, hp, hw]

/-- The frozen inverse-cusp-count remainder cannot hold for the original
genus-two volume normalization. -/
theorem genusTwo_cusp_inverse_count_obstruction (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) :
    ¬ ∃ B : ℝ, 0 < B ∧
      (fun n : ℕ => cuspVolume G 2 n / fixedGenusCuspScale 2 n - B)
        =O[atTop] (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
  rintro ⟨B, hB, hO⟩
  let f : ℕ → ℝ := fun n => cuspVolume G 2 n / fixedGenusCuspScale 2 n
  let w : ℕ → ℝ := fun n => (n : ℝ) + 1
  obtain ⟨B₀, C₀, hB₀, hC₀, hpos⟩ := genusTwo_cusp_half_order P
  have hpos' : Tendsto (fun n => w n ^ (1 / 2 : ℝ) * (f n - B₀)) atTop (𝓝 C₀) := by
    apply hpos.congr
    intro n
    rw [show f n = _ from genusTwo_cusp_ratio_eq P G n]
  obtain ⟨C, hC, hbound⟩ := hO.exists_pos
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have ht : Tendsto w atTop atTop := nat_succ_real_tendsto
  have hInv : Tendsto (fun n => w n ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp ht
  have hB₀lim : Tendsto f atTop (𝓝 B₀) := by
    have h := (hpos'.mul hInv).add_const B₀
    rw [mul_zero, zero_add] at h
    apply h.congr
    intro n
    change w n ^ (1 / 2 : ℝ) * (f n - B₀) * w n ^ (-(1 / 2) : ℝ) + B₀ = f n
    rw [Real.rpow_neg (hw n).le, mul_right_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos (hw n) _).ne',
      one_mul, sub_add_cancel]
  have hBlim : Tendsto f atTop (𝓝 B) := by
    have hC0 : Tendsto (fun n => C * (w n)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).const_mul C
    have hd : Tendsto (fun n => f n - B) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ hC0
      filter_upwards [hbound.bound] with n hn
      change ‖f n - B‖ ≤ C * ‖(w n)⁻¹‖ at hn
      simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw n))] using hn
    simpa only [zero_add, sub_add_cancel] using hd.add_const B
  have hBB₀ : B = B₀ := tendsto_nhds_unique hBlim hB₀lim
  have hzero : Tendsto (fun n => w n ^ (1 / 2 : ℝ) * (f n - B₀)) atTop (𝓝 0) := by
    have hv : Tendsto (fun n => C * w n ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInv.const_mul C
    apply squeeze_zero_norm' _ hv
    filter_upwards [hbound.bound] with n hn
    change ‖f n - B‖ ≤ C * ‖(w n)⁻¹‖ at hn
    simp only [hBB₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw n))] at hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw n).le _)]
    apply (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (hw n).le _)).trans_eq
    calc
      _ = C * (w n ^ (1 / 2 : ℝ) / w n ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_sub (hw n), show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring]
  exact hC₀.ne' (tendsto_nhds_unique hpos' hzero)

end WP.FixedGenus
