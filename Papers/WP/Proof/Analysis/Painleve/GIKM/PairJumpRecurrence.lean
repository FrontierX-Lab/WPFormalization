import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRadicalJoint
import Papers.WP.Proof.Analysis.Painleve.BorelPICoefficientIdentification
import Papers.WP.Proof.HigherOrder.PainleveInstantonScaling

/-! The actual fractional-pair ODE determines all normalized Gamma-weighted
coefficients; no agreement with the canonical jump table is an input. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter Complex Metric MeasureTheory PowerSeries
open WP.Analysis.PainleveBorel WP.HigherOrder
open scoped Topology

lemma pair_coeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    WP.coeff (fun z => f z + g z) n = WP.coeff f n + WP.coeff g n := by
  simpa only [taylor_coeff, map_add] using
    congrArg (PowerSeries.coeff n) (taylor_add hf hg)

lemma pair_coeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    WP.coeff (fun z => f z - g z) n = WP.coeff f n - WP.coeff g n := by
  simpa only [taylor_coeff, map_sub] using
    congrArg (PowerSeries.coeff n) (taylor_sub hf hg)

lemma pair_coeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    WP.coeff (fun z => c * f z) n = c * WP.coeff f n := by
  simpa only [taylor_coeff, PowerSeries.coeff_C_mul] using
    congrArg (PowerSeries.coeff n) (taylor_const_mul c f)

lemma pair_coeff_deriv (f : ℂ → ℂ) (n : ℕ) :
    WP.coeff (deriv f) n = (n + 1 : ℂ) * WP.coeff f (n + 1) := by
  simpa only [taylor_coeff, PowerSeries.coeff_derivative, mul_comm] using
    congrArg (PowerSeries.coeff n) (taylor_deriv (f := f))

lemma pair_coeff_id_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    WP.coeff (fun z => z * deriv f z) n = (n : ℂ) * WP.coeff f n := by
  have h := congrArg (PowerSeries.coeff n)
    (taylor_mul (f := fun z : ℂ => z) (g := deriv f) analyticAt_id hf.deriv)
  rw [taylor_id, taylor_deriv] at h
  cases n with
  | zero => simpa only [taylor_coeff, PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul] using h
  | succ n =>
    simpa only [taylor_coeff, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      Nat.cast_add, Nat.cast_one, mul_comm] using h

lemma pair_coeff_const (c : ℂ) (n : ℕ) :
    WP.coeff (fun _ : ℂ => c) n = if n = 0 then c else 0 := by
  simpa only [taylor_coeff, PowerSeries.coeff_C] using
    congrArg (PowerSeries.coeff n) (taylor_const c)

lemma actual_pair_taylor_equation {ρ : ℝ} (hρ : 0 < ρ) (hρq : ρ < 1 / 4)
    {A : ℂ → ℂ} (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ))
    (hAd : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput nativeBorelPairKernel A z) z)
    (n : ℕ) :
    2 * (n + 1 : ℂ) * WP.coeff A (n + 1) =
      ((n : ℂ) - 1 / 2) * WP.coeff A n -
        ∑ j ∈ Finset.range (n + 1), WP.coeff nativeBorelPairKernel j * WP.coeff A (n - j) *
          ∫ t : ℝ in 0..1, (Real.sqrt t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ (n - j) := by
  let r := ρ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hk : AnalyticOnNhd ℂ nativeBorelPairKernel (closedBall (0 : ℂ) (2 * r)) :=
    nativeBorelPairKernel_analytic_closedHalfBall.mono
      (closedBall_subset_closedBall (by dsimp [r]; linarith))
  have hAc : AnalyticOnNhd ℂ A (closedBall (0 : ℂ) r) :=
    hA.mono (closedBall_subset_ball (by dsimp [r]; linarith))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have ha := hA 0 h0
  have hi := (pairKernelAverage_analyticOnNhd hr hk Real.continuous_sqrt.continuousOn
    (hAc.mono ball_subset_closedBall)) 0 (mem_ball_self hr)
  let L : ℂ → ℂ := fun z =>
    2 * deriv A z - z * deriv A z + (1 / 2 : ℂ) * A z +
      pairKernelAverage nativeBorelPairKernel Real.sqrt A z
  have he : L =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hz0 : (2 : ℂ) - z ≠ 0 := by
      intro hh
      have hez : z = 2 := by linear_combination -hh
      have hn : ‖z‖ < ρ := by simpa only [mem_ball, dist_zero_right] using hz
      rw [hez, Complex.norm_two] at hn
      linarith
    have hd := (hAd z hz).deriv
    dsimp [pairAInput] at hd
    dsimp [L]
    rw [hd]
    field_simp
    ring
  have hc : WP.coeff L n = 0 := by
    unfold WP.coeff
    rw [he.iteratedDeriv_eq]
    simp
  have htwo : AnalyticAt ℂ (fun z => (2 : ℂ) * deriv A z) 0 :=
    analyticAt_const.mul ha.deriv
  have hxder : AnalyticAt ℂ (fun z => z * deriv A z) 0 := analyticAt_id.mul ha.deriv
  have hf₁ := htwo.sub hxder
  have hf₂ : AnalyticAt ℂ (fun z => (1 / 2 : ℂ) * A z) 0 := analyticAt_const.mul ha
  change WP.coeff (fun z =>
    (2 * deriv A z - z * deriv A z + (1 / 2 : ℂ) * A z) +
      pairKernelAverage nativeBorelPairKernel Real.sqrt A z) n = 0 at hc
  rw [pair_coeff_add (f := fun z => 2 * deriv A z - z * deriv A z + (1 / 2 : ℂ) * A z)
      (g := pairKernelAverage nativeBorelPairKernel Real.sqrt A) (hf₁.add hf₂) hi,
    pair_coeff_add (f := fun z => 2 * deriv A z - z * deriv A z)
      (g := fun z => (1 / 2 : ℂ) * A z) hf₁ hf₂,
    pair_coeff_sub (f := fun z => 2 * deriv A z) (g := fun z => z * deriv A z) htwo hxder,
    pair_coeff_const_mul, pair_coeff_const_mul, pair_coeff_deriv, pair_coeff_id_deriv ha,
    coeff_pairKernelAverage hr hk hAc Real.continuous_sqrt.continuousOn] at hc
  linear_combination hc

lemma nativePairKernel_coefficient (n : ℕ) :
    WP.coeff nativeBorelPairKernel n =
      (n + 1 : ℂ) * (coefficient (n + 1) : ℂ) - if n = 0 then 1 else 0 := by
  have h0 : (0 : ℂ) ∈ WP.External.PainleveAnalytic.borelSlit := by
    simp [WP.External.PainleveAnalytic.borelSlit]
  have ha := slitBorelH_analytic 0 h0
  change WP.coeff (fun z => deriv slitBorelH z - (fun _ : ℂ => 1) z) n = _
  rw [pair_coeff_sub ha.deriv analyticAt_const, pair_coeff_deriv,
    slitBorelH_coefficient, pair_coeff_const]

lemma nativePairKernel_factorial (n : ℕ) :
    WP.coeff nativeBorelPairKernel n * (n.factorial : ℂ) =
      (integratedCoefficient (n + 1) : ℂ) - if n = 0 then 1 else 0 := by
  rw [nativePairKernel_coefficient]
  by_cases hn : n = 0
  · subst n
    simp [integratedCoefficient_one, coefficient_initial.1]
  · rw [ite_eq_right hn]
    simp only [sub_zero, integratedCoefficient, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Rat.cast_mul, Rat.cast_natCast]
    push_cast
    ring

def pairGammaCoefficient (A : ℂ → ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * halfGamma n * WP.coeff A n

lemma pairGamma_moment_term (A : ℂ → ℂ) (n j : ℕ) (hj : j ≤ n) :
    (-1 : ℂ) ^ n * halfGamma (n + 1) *
      (WP.coeff nativeBorelPairKernel j * WP.coeff A (n - j) *
        ∫ t : ℝ in 0..1, (Real.sqrt t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ (n - j)) =
      (WP.coeff nativeBorelPairKernel j * (j.factorial : ℂ)) * pairGammaCoefficient A (n - j) := by
  have hm := halfGamma_pair_moment j (n - j)
  rw [show j + (n - j) + 1 = n + 1 by omega] at hm
  have hs : (-1 : ℂ) ^ n * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (n - j) := by
    rw [← pow_add, show n + j = (n - j) + 2 * j by omega, pow_add, pow_mul]
    norm_num
  calc
    _ = WP.coeff nativeBorelPairKernel j * WP.coeff A (n - j) *
        ((-1 : ℂ) ^ n * (halfGamma (n + 1) *
          ∫ t : ℝ in 0..1, (Real.sqrt t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ (n - j))) := by ring
    _ = WP.coeff nativeBorelPairKernel j * WP.coeff A (n - j) *
        ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ j * (j.factorial : ℂ) * halfGamma (n - j))) := by rw [hm]
    _ = WP.coeff nativeBorelPairKernel j * (j.factorial : ℂ) *
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ j) * halfGamma (n - j) * WP.coeff A (n - j) := by ring
    _ = _ := by rw [hs]; unfold pairGammaCoefficient; ring

lemma actual_pairGamma_dense_recursion {ρ : ℝ} (hρ : 0 < ρ) (hρq : ρ < 1 / 4)
    {A : ℂ → ℂ} (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ))
    (hAd : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput nativeBorelPairKernel A z) z)
    (n : ℕ) :
    2 * (n + 1 : ℂ) * pairGammaCoefficient A (n + 1) =
      (∑ j ∈ Finset.range (n + 1), (integratedCoefficient (j + 1) : ℂ) *
        pairGammaCoefficient A (n - j)) -
      ((n : ℂ) * (n + 1) + 1 / 4) * pairGammaCoefficient A n := by
  have he := congrArg (fun z : ℂ => (-1 : ℂ) ^ n * halfGamma (n + 1) * z)
    (actual_pair_taylor_equation hρ hρq hA hAd n)
  have hl : (-1 : ℂ) ^ n * halfGamma (n + 1) *
      (2 * (n + 1 : ℂ) * WP.coeff A (n + 1)) =
      -2 * (n + 1 : ℂ) * pairGammaCoefficient A (n + 1) := by
    unfold pairGammaCoefficient
    rw [pow_succ]
    ring
  have hr : (-1 : ℂ) ^ n * halfGamma (n + 1) *
      (((n : ℂ) - 1 / 2) * WP.coeff A n) =
      ((n : ℂ) - 1 / 2) * ((n : ℂ) + 3 / 2) * pairGammaCoefficient A n := by
    rw [halfGamma_succ]
    unfold pairGammaCoefficient
    ring
  have hs : (-1 : ℂ) ^ n * halfGamma (n + 1) *
      (∑ j ∈ Finset.range (n + 1), WP.coeff nativeBorelPairKernel j * WP.coeff A (n - j) *
        ∫ t : ℝ in 0..1, (Real.sqrt t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ (n - j)) =
      ∑ j ∈ Finset.range (n + 1),
        (WP.coeff nativeBorelPairKernel j * (j.factorial : ℂ)) *
          pairGammaCoefficient A (n - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact pairGamma_moment_term A n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hk : (∑ j ∈ Finset.range (n + 1),
      (WP.coeff nativeBorelPairKernel j * (j.factorial : ℂ)) * pairGammaCoefficient A (n - j)) =
      (∑ j ∈ Finset.range (n + 1), (integratedCoefficient (j + 1) : ℂ) *
        pairGammaCoefficient A (n - j)) - pairGammaCoefficient A n := by
    simp_rw [nativePairKernel_factorial, sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp
  rw [mul_sub, hl, hr, hs, hk] at he
  linear_combination -he

lemma integrated_pair_sum (v : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (integratedCoefficient (j + 1) : ℂ) * v (n - j)) =
      ∑ g ∈ Finset.Icc 2 ((n + 2) / 2), (nativeOddCoefficient g : ℂ) * v (n + 2 - 2 * g) := by
  let S := (Finset.range (n + 1)).filter (fun j => 2 ≤ j ∧ j % 2 = 0)
  have hs : (∑ j ∈ Finset.range (n + 1), (integratedCoefficient (j + 1) : ℂ) * v (n - j)) =
      ∑ j ∈ S, (integratedCoefficient (j + 1) : ℂ) * v (n - j) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hjS
    have hn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hbad : ¬ (2 ≤ j ∧ j % 2 = 0) := by
      intro h
      exact hjS (Finset.mem_filter.mpr ⟨hj, h⟩)
    by_cases hj0 : j = 0
    · subst j
      simp [integratedCoefficient_one]
    have heven : (j + 1) % 2 = 0 := by omega
    rw [integratedCoefficient_even (j + 1) heven]
    simp
  rw [hs]
  apply Finset.sum_bij (fun j _ => (j + 2) / 2)
  · intro j hj
    obtain ⟨hj, hj2, hjp⟩ := Finset.mem_filter.mp hj
    have hjn := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj k hk he
    obtain ⟨_, hj2, hjp⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hk2, hkp⟩ := Finset.mem_filter.mp hk
    omega
  · intro g hg
    obtain ⟨hg2, hgn⟩ := Finset.mem_Icc.mp hg
    refine ⟨2 * g - 2, ?_, by omega⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro j hj
    obtain ⟨hj, hj2, hjp⟩ := Finset.mem_filter.mp hj
    have hjn := Finset.mem_range.mp hj
    unfold nativeOddCoefficient
    rw [show 2 * ((j + 2) / 2) - 1 = j + 1 by omega,
      show n + 2 - 2 * ((j + 2) / 2) = n - j by omega]

lemma nativeOddCoefficient_complex_scaled {g : ℕ} (hg : 2 ≤ g) :
    (nativeOddCoefficient g : ℂ) = (zeroInstantonCoefficient g : ℂ) *
      (WP.External.painleveAction : ℂ) ^ (2 * g) := by
  have h := congrArg (fun q : ℚ => (q : ℂ)) (nativeOddCoefficient_eq_PI hg)
  push_cast at h
  rw [h, pow_mul, ← Complex.ofReal_pow, painleveAction_sq]
  norm_num

lemma jumpCoefficient_complex_dense_recursion (n : ℕ) :
    2 * (n + 1 : ℂ) * (jumpCoefficient (n + 1) : ℂ) =
      (∑ j ∈ Finset.range (n + 1), (integratedCoefficient (j + 1) : ℂ) *
        (jumpCoefficient (n - j) : ℂ)) -
      ((n : ℂ) * (n + 1) + 1 / 4) * (jumpCoefficient n : ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (jumpCoefficient_real_scaled_recursion n)
  push_cast at h
  rw [integrated_pair_sum (fun j => (jumpCoefficient j : ℂ)) n]
  have he : (∑ g ∈ Finset.Icc 2 ((n + 2) / 2), (nativeOddCoefficient g : ℂ) *
      (jumpCoefficient (n + 2 - 2 * g) : ℂ)) =
      ∑ g ∈ Finset.Icc 2 ((n + 2) / 2), (zeroInstantonCoefficient g : ℂ) *
        (WP.External.painleveAction : ℂ) ^ (2 * g) *
          (jumpCoefficient (n + 2 - 2 * g) : ℂ) := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [nativeOddCoefficient_complex_scaled (Finset.mem_Icc.mp hg).1]
  rw [he]
  exact h

/-- All actual fractional-pair Taylor coefficients have the uniquely forced
canonical one-instanton normalization. No coefficient agreement is assumed. -/
theorem actual_pairGamma_eq_jumpCoefficient {ρ : ℝ} (hρ : 0 < ρ) (hρq : ρ < 1 / 4)
    {A : ℂ → ℂ} (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ))
    (hAd : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput nativeBorelPairKernel A z) z)
    (n : ℕ) : pairGammaCoefficient A n = (halfGamma 0 * A 0) * (jumpCoefficient n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pairGammaCoefficient, WP.coeff]
    | succ n =>
      have hpair := actual_pairGamma_dense_recursion hρ hρq hA hAd n
      have hcanonical := jumpCoefficient_complex_dense_recursion n
      have he : (∑ j ∈ Finset.range (n + 1), (integratedCoefficient (j + 1) : ℂ) *
          pairGammaCoefficient A (n - j)) =
          (halfGamma 0 * A 0) * (∑ j ∈ Finset.range (n + 1),
            (integratedCoefficient (j + 1) : ℂ) * (jumpCoefficient (n - j) : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih (n - j) (by omega)]
        ring
      rw [he, ih n (by omega)] at hpair
      have hn : (2 : ℂ) * (n + 1) ≠ 0 := by
        apply mul_ne_zero (by norm_num)
        exact_mod_cast (show n + 1 ≠ 0 by omega)
      apply mul_left_cancel₀ hn
      linear_combination hpair - (halfGamma 0 * A 0) * hcanonical

end WP.Analysis.PainleveOrderedJumpActual
