import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraAnalytic
import Papers.WP.Proof.Analysis.Taylor

/-! Taylor coefficients of the actual weighted analytic-pair integral.
Every interchange is proved on the fixed compact real parameter interval. -/
noncomputable section
namespace WP.Analysis.PainleveOrderedJumpActual
open Set Filter Complex Metric MeasureTheory
open WP.Analysis.PainleveBorel
open scoped Topology

lemma analyticOnNhd_iteratedDeriv {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (n : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

lemma mul_ball_mem {r : ℝ} {z c : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hc : ‖c‖ ≤ 1) :
    c * z ∈ ball (0 : ℂ) r := by
  rw [mem_ball, dist_zero_right] at hz ⊢
  exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hc (norm_nonneg z)).trans_lt
    (by simpa only [one_mul] using hz))

lemma iteratedDeriv_comp_mul_local {r : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) r)) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    iteratedDeriv n (fun x => f (c * x)) z = c ^ n * iteratedDeriv n f (c * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun x => f (c * x)) =ᶠ[𝓝 z]
        fun x => c ^ n * iteratedDeriv n f (c * x) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact ih hx
    have hd := (((analyticOnNhd_iteratedDeriv hf n) _ (mul_ball_mem hz hc))
      |>.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).const_mul c)).const_mul (c ^ n)
    simp only [Function.comp_def] at hd
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv, iteratedDeriv_succ]
    simp only [mul_one]
    ring

lemma real_fraction_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(t : ℂ)‖ ≤ 1 ∧ ‖(t : ℂ) - 1‖ ≤ 1 := by
  constructor
  · simpa only [Complex.norm_of_nonneg ht.1] using ht.2
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0)]
    linarith [ht.1]

def weightedPairJet (n : ℕ) (k A : ℂ → ℂ) (w : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
    ((w t * (t - 1) ^ j * t ^ (n - j) : ℝ) : ℂ) *
      iteratedDeriv j k (((t : ℂ) - 1) * z) *
        iteratedDeriv (n - j) A ((t : ℂ) * z)

lemma weightedPairJet_eq {r : ℝ} {k A : ℂ → ℂ}
    (hk : AnalyticOnNhd ℂ k (ball (0 : ℂ) r))
    (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) r))
    (w : ℝ → ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv n (fun x => (w t : ℂ) * k (((t : ℂ) - 1) * x) * A ((t : ℂ) * x)) z =
      weightedPairJet n k A w z t := by
  have hkz := (hk _ (mul_ball_mem hz (real_fraction_norm ht).2)).comp
    (analyticAt_const.mul analyticAt_id)
  have hAz := (hA _ (mul_ball_mem hz (real_fraction_norm ht).1)).comp
    (analyticAt_const.mul analyticAt_id)
  have he : (fun x => (w t : ℂ) * k (((t : ℂ) - 1) * x) * A ((t : ℂ) * x)) =
      fun x => (w t : ℂ) * (k (((t : ℂ) - 1) * x) * A ((t : ℂ) * x)) := by
    funext x
    ring
  rw [he, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (f := fun x : ℂ => k (((t : ℂ) - 1) * x))
      (g := fun x : ℂ => A ((t : ℂ) * x)) hkz.contDiffAt hAz.contDiffAt,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedDeriv_comp_mul_local hk (real_fraction_norm ht).2 j hz,
    iteratedDeriv_comp_mul_local hA (real_fraction_norm ht).1 (n - j) hz]
  push_cast
  ring

lemma weightedPairJet_continuousOn {r : ℝ} (hr : 0 ≤ r) {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * r)))
    (hA : AnalyticOnNhd ℂ A (closedBall (0 : ℂ) r))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (n : ℕ) :
    ContinuousOn (fun p : ℂ × ℝ => weightedPairJet n k A w p.1 p.2)
      (closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) := by
  apply continuousOn_finsetSum
  intro j hj
  have hwj : ContinuousOn (fun t : ℝ => w t * (t - 1) ^ j * t ^ (n - j)) (Icc 0 1) :=
    (hw.mul ((continuous_id.sub continuous_const).pow j).continuousOn).mul
      (continuous_id.pow (n - j)).continuousOn
  simpa only [mul_assoc] using ((pairKernelIntegrand_continuousOn hr
    (analyticOnNhd_iteratedDeriv hk j).continuousOn hwj
    (analyticOnNhd_iteratedDeriv hA (n - j)).continuousOn).const_mul (n.choose j : ℂ))

lemma weightedPairJet_hasDerivAt {r : ℝ} {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : AnalyticOnNhd ℂ k (ball (0 : ℂ) r))
    (hA : AnalyticOnNhd ℂ A (ball (0 : ℂ) r)) (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x => weightedPairJet n k A w x t) (weightedPairJet (n + 1) k A w z t) z := by
  let f : ℂ → ℂ := fun x => (w t : ℂ) * k (((t : ℂ) - 1) * x) * A ((t : ℂ) * x)
  have hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) r) := by
    intro x hx
    exact (analyticAt_const.mul ((hk _ (mul_ball_mem hx (real_fraction_norm ht).2)).comp
      (analyticAt_const.mul analyticAt_id))).mul
      ((hA _ (mul_ball_mem hx (real_fraction_norm ht).1)).comp
        (analyticAt_const.mul analyticAt_id))
  have he : (fun x => weightedPairJet n k A w x t) =ᶠ[𝓝 z] iteratedDeriv n f := by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact (weightedPairJet_eq hk hA w n hx ht).symm
  have hd := ((analyticOnNhd_iteratedDeriv hf n) z hz).differentiableAt.hasDerivAt
  rw [← iteratedDeriv_succ, weightedPairJet_eq hk hA w (n + 1) hz ht] at hd
  exact hd.congr_of_eventuallyEq he

lemma iteratedDeriv_weightedPairIntegral {r : ℝ} (hr : 0 < r) {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * r)))
    (hA : AnalyticOnNhd ℂ A (closedBall (0 : ℂ) r))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    iteratedDeriv n (pairKernelAverage k w A) z =
      ∫ t : ℝ in 0..1, weightedPairJet n k A w z t := by
  have hk' := hk.mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith : r ≤ 2 * r)))
  have hA' := hA.mono ball_subset_closedBall
  have hcont (n : ℕ) := (weightedPairJet_continuousOn hr.le hk hA hw n).mono
    (Set.prod_mono ball_subset_closedBall Subset.rfl)
  induction n generalizing z with
  | zero => simp [pairKernelAverage, weightedPairJet]
  | succ n ih =>
    have he : iteratedDeriv n (pairKernelAverage k w A) =ᶠ[𝓝 z]
        fun x => ∫ t : ℝ in 0..1, weightedPairJet n k A w x t := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      exact ih hx
    have hd := hasDerivAt_unitInterval_integral_of_continuousOn isOpen_ball (hcont n)
      (hcont (n + 1)) (fun x hx t ht => weightedPairJet_hasDerivAt hk' hA' n hx ht) hz
    rw [iteratedDeriv_succ, he.deriv_eq, hd.deriv]

/-- Exact finite Taylor coefficient; the fractional beta moment remains an
actual integral here and is evaluated separately. -/
theorem coeff_pairKernelAverage {r : ℝ} (hr : 0 < r) {k A : ℂ → ℂ} {w : ℝ → ℝ}
    (hk : AnalyticOnNhd ℂ k (closedBall (0 : ℂ) (2 * r)))
    (hA : AnalyticOnNhd ℂ A (closedBall (0 : ℂ) r))
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (n : ℕ) :
    WP.coeff (pairKernelAverage k w A) n =
      ∑ j ∈ Finset.range (n + 1), WP.coeff k j * WP.coeff A (n - j) *
        ∫ t : ℝ in 0..1, (w t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ (n - j) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := by simpa using hr
  have hi (j : ℕ) : IntervalIntegrable
      (fun t : ℝ => (n.choose j : ℂ) *
        ((w t * (t - 1) ^ j * t ^ (n - j) : ℝ) : ℂ) *
          iteratedDeriv j k (((t : ℂ) - 1) * 0) *
            iteratedDeriv (n - j) A ((t : ℂ) * 0)) volume 0 1 := by
    have hwj : ContinuousOn (fun t : ℝ => w t * (t - 1) ^ j * t ^ (n - j)) (Icc 0 1) :=
      (hw.mul ((continuous_id.sub continuous_const).pow j).continuousOn).mul
        (continuous_id.pow (n - j)).continuousOn
    have hc := ((pairKernelIntegrand_continuousOn hr.le
      (analyticOnNhd_iteratedDeriv hk j).continuousOn hwj
      (analyticOnNhd_iteratedDeriv hA (n - j)).continuousOn).const_mul (n.choose j : ℂ)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => And.intro (mem_closedBall_self hr.le) ht)
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    simpa only [Function.comp_def, id_eq, mul_assoc] using hc
  unfold WP.coeff
  rw [iteratedDeriv_weightedPairIntegral hr hk hA hw n h0]
  unfold weightedPairJet
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hb : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have he : (fun t : ℝ => (n.choose j : ℂ) *
      ((w t * (t - 1) ^ j * t ^ (n - j) : ℝ) : ℂ) *
        iteratedDeriv j k (((t : ℂ) - 1) * 0) *
          iteratedDeriv (n - j) A ((t : ℂ) * 0)) = fun t =>
      ((n.choose j : ℂ) * iteratedDeriv j k 0 * iteratedDeriv (n - j) A 0) *
        ((w t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ (n - j)) := by
    funext t
    push_cast
    ring
  rw [he, intervalIntegral.integral_const_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hj0 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hd0 : ((n - j).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - j).factorial_ne_zero
  field_simp
  linear_combination (iteratedDeriv j k 0 * iteratedDeriv (n - j) A 0 *
    (∫ t : ℝ in 0..1, (w t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ (n - j))) * hb

/-- Half-integer Gamma weight appropriate to the primitive's square-root term. -/
def halfGamma (n : ℕ) : ℂ := Complex.Gamma ((n : ℂ) + 3 / 2)

lemma halfGamma_succ (n : ℕ) : halfGamma (n + 1) = ((n : ℂ) + 3 / 2) * halfGamma n := by
  have hn : (n : ℂ) + 3 / 2 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa only [halfGamma, Nat.cast_add, Nat.cast_one,
    show (n : ℂ) + 1 + 3 / 2 = ((n : ℂ) + 3 / 2) + 1 by ring] using
    Complex.Gamma_add_one ((n : ℂ) + 3 / 2) hn

lemma halfGamma_ne_zero (n : ℕ) : halfGamma n ≠ 0 := by
  have he : (n : ℂ) + 3 / 2 = (((n : ℝ) + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [halfGamma, he, Complex.Gamma_ofReal]
  exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'

lemma ofReal_sqrt_eq_cpow (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
  have hs : Complex.sqrt (t : ℂ) = (Real.sqrt t : ℂ) := by
    simpa only [Complex.ofReal_re] using
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ht)
  rw [← hs, Complex.sqrt]
  norm_num

lemma halfGamma_zero : halfGamma 0 = (Real.sqrt Real.pi : ℂ) / 2 := by
  have h := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
  norm_num only [halfGamma, Nat.cast_zero, zero_add, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    Complex.Gamma_one_half_eq] at h ⊢
  rw [← ofReal_sqrt_eq_cpow Real.pi Real.pi_pos.le] at h
  rw [h]
  ring

lemma sqrt_pair_moment_beta (j l : ℕ) :
    (∫ t : ℝ in 0..1, (Real.sqrt t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ l) =
      (-1 : ℂ) ^ j * Complex.betaIntegral ((l : ℂ) + 3 / 2) ((j : ℂ) + 1) := by
  unfold Complex.betaIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have harg : (l : ℂ) + 3 / 2 - 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith [Nat.cast_nonneg (α := ℝ) l]
  by_cases ht0 : t = 0
  · subst t
    simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul, Complex.zero_cpow harg,
      mul_zero]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hs : (Real.sqrt t : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
    have hsq : Complex.sqrt (t : ℂ) = (Real.sqrt t : ℂ) := by
      simpa only [Complex.ofReal_re] using
        Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ht'.1)
    rw [← hsq, Complex.sqrt]
    norm_num
  rw [show (l : ℂ) + 3 / 2 - 1 = (l : ℂ) + 1 / 2 by ring,
    show (j : ℂ) + 1 - 1 = (j : ℂ) by ring,
    Complex.cpow_add _ _ htc, Complex.cpow_natCast, Complex.cpow_natCast, hs,
    show (t : ℂ) - 1 = -(1 - (t : ℂ)) by ring, neg_pow]
  ring

/-- The exact beta-factor cancellation which produces the original jump
recurrence, with no formal matching premise. -/
lemma halfGamma_pair_moment (j l : ℕ) :
    halfGamma (j + l + 1) *
      (∫ t : ℝ in 0..1, (Real.sqrt t : ℂ) * ((t : ℂ) - 1) ^ j * (t : ℂ) ^ l) =
      (-1 : ℂ) ^ j * (j.factorial : ℂ) * halfGamma l := by
  have hu : 0 < ((l : ℂ) + 3 / 2).re := by norm_num; positivity
  have hv : 0 < ((j : ℂ) + 1).re := by norm_num; positivity
  have he : ((j + l + 1 : ℕ) : ℂ) + 3 / 2 =
      ((l : ℂ) + 3 / 2) + ((j : ℂ) + 1) := by push_cast; ring
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  rw [sqrt_pair_moment_beta, halfGamma, he]
  calc
    _ = (-1 : ℂ) ^ j *
        (Complex.Gamma (((l : ℂ) + 3 / 2) + ((j : ℂ) + 1)) *
          Complex.betaIntegral ((l : ℂ) + 3 / 2) ((j : ℂ) + 1)) := by ring
    _ = _ := by rw [← h, Complex.Gamma_nat_eq_factorial]; unfold halfGamma; ring

end WP.Analysis.PainleveOrderedJumpActual
