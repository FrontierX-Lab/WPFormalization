import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Positive coefficients and the positive-real boundary singularity

The scalar change-of-origin series has its exact binomial coefficients.
For nonnegative real coefficients this gives a reverse radius estimate:
a convergent positive translate forces convergence up to the sum of the two
radii. Complexification preserves the radii. A hypothetical analytic
extension at the positive finite radius contradicts this reverse estimate.
-/

noncomputable section
namespace WP.Analysis
open scoped BigOperators Topology NNReal ENNReal
open Filter
set_option maxHeartbeats 1200000

/-- The ordinary binomial coefficient in the scalar change-of-origin series. -/
theorem scalar_changeOriginSeries_term {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : ℕ → 𝕜) (a : 𝕜) (k l : ℕ) :
    (((FormalMultilinearSeries.ofScalars 𝕜 c).changeOriginSeries k l)
      (fun _ => a)) (fun _ => 1) =
      ((k + l).choose l : 𝕜) * a ^ l * c (k + l) := by
  classical
  simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply,
    FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
    smul_eq_mul]
  have hprod (s : {s : Finset (Fin (k + l)) // s.card = l}) :
      (∏ j, (s.val.piecewise (fun _ => a) (fun _ => (1 : 𝕜))) j) = a ^ l := by
    simp [Finset.piecewise, s.property]
  simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact scalar Taylor coefficients after shifting by a point inside the radius. -/
theorem scalar_changeOrigin_coeff {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (c : ℕ → 𝕜) (a : 𝕜)
    (ha : (‖a‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars 𝕜 c).radius) (k : ℕ) :
    ((FormalMultilinearSeries.ofScalars 𝕜 c).changeOrigin a).coeff k =
      ∑' l : ℕ, ((k + l).choose l : 𝕜) * a ^ l * c (k + l) := by
  have hsum := (FormalMultilinearSeries.ofScalars 𝕜 c).hasFPowerSeriesOnBall_changeOrigin k
    (bot_le.trans_lt ha)
  have ha' : a ∈ Metric.eball (0 : 𝕜) (FormalMultilinearSeries.ofScalars 𝕜 c).radius :=
    mem_eball_zero_iff.mpr ha
  have h := ContinuousMultilinearMap.hasSum_eval (hsum.hasSum ha') (fun _ => (1 : 𝕜))
  simpa only [zero_add, scalar_changeOriginSeries_term, FormalMultilinearSeries.coeff, Pi.one_def]
    using h.tsum_eq.symm

theorem real_changeOrigin_coeff_nonneg (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (a : ℝ) (ha0 : 0 ≤ a)
    (ha : (‖a‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius) (k : ℕ) :
    0 ≤ ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin a).coeff k := by
  rw [scalar_changeOrigin_coeff c a ha k]
  apply tsum_nonneg
  intro l
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 _)) (hc _)

theorem real_changeOrigin_coeff_lower (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (a : ℝ) (ha0 : 0 ≤ a)
    (ha : (‖a‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius) (k l : ℕ) :
    ((k + l).choose l : ℝ) * a ^ l * c (k + l) ≤
      ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin a).coeff k := by
  have hsum := (FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall_changeOrigin k
    (bot_le.trans_lt ha)
  have ha' : a ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    mem_eball_zero_iff.mpr ha
  have h := ContinuousMultilinearMap.hasSum_eval (hsum.hasSum ha') (fun _ => (1 : ℝ))
  simp only [zero_add, scalar_changeOriginSeries_term] at h
  exact (h.summable.le_tsum l (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 _)) (hc _))).trans_eq h.tsum_eq


/-- For nonnegative coefficients, a convergent positive translate forces the
original convergence radius to include the sum of the two distances. -/
theorem real_radius_ge_of_shift (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (a b : ℝ≥0)
    (ha : (a : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius)
    (hb : (b : ℝ≥0∞) < ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin (a : ℝ)).radius) :
    ((a + b : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  let q := p.changeOrigin (a : ℝ)
  have ha' : (‖(a : ℝ)‖₊ : ℝ≥0∞) < p.radius := by simpa using ha
  have hnon (k : ℕ) : 0 ≤ q.coeff k := real_changeOrigin_coeff_nonneg c hc a a.property ha' k
  have hnorm (k : ℕ) : ‖q k‖ = q.coeff k := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.norm_eq_abs, abs_of_nonneg (hnon k)]
  have hs : Summable (fun k => q.coeff k * (b : ℝ) ^ k) := by
    simpa only [hnorm] using q.summable_norm_mul_pow hb
  apply p.le_radius_of_bound (∑' k, q.coeff k * (b : ℝ) ^ k)
  intro n
  have hexpand : c n * ((a : ℝ) + b) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℕ) : ℝ) * (a : ℝ) ^ (n - k) * c n * (b : ℝ) ^ k := by
    rw [add_comm (a : ℝ) (b : ℝ), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  calc
    ‖p n‖ * ((a + b : ℝ≥0) : ℝ) ^ n = c n * ((a : ℝ) + b) ^ n := by
      simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
        abs_of_nonneg (hc n), NNReal.coe_add]
    _ = _ := hexpand
    _ ≤ ∑ k ∈ Finset.range (n + 1), q.coeff k * (b : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hterm := real_changeOrigin_coeff_lower c hc a a.property ha' k (n-k)
      rw [Nat.add_sub_of_le hkn, Nat.choose_symm hkn] at hterm
      exact mul_le_mul_of_nonneg_right hterm (pow_nonneg b.property _)
    _ ≤ _ := hs.sum_le_tsum _ (fun k hk => mul_nonneg (hnon k) (pow_nonneg b.property _))


/-- Complexifying a real scalar series preserves its exact convergence radius. -/
theorem ofReal_series_radius (c : ℕ → ℝ) :
    (FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))).radius =
      (FormalMultilinearSeries.ofScalars ℝ c).radius := by
  apply le_antisymm <;> apply FormalMultilinearSeries.radius_le_of_le <;> intro n <;>
    simp only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, le_refl]

/-- Real positive translation commutes with complexification, at coefficient level. -/
theorem ofReal_changeOrigin_coeff (c : ℕ → ℝ) (a : ℝ)
    (ha : (‖a‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius) (k : ℕ) :
    ((FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))).changeOrigin (a : ℂ)).coeff k =
      (((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin a).coeff k : ℂ) := by
  have ha' : (‖(a : ℂ)‖₊ : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))).radius := by
    simpa only [ofReal_series_radius, Complex.nnnorm_real] using ha
  rw [scalar_changeOrigin_coeff _ _ ha', scalar_changeOrigin_coeff _ _ ha,
    Complex.ofReal_tsum]
  apply tsum_congr
  intro l
  push_cast
  rfl

theorem ofReal_changeOrigin_radius (c : ℕ → ℝ) (a : ℝ)
    (ha : (‖a‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius) :
    ((FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))).changeOrigin (a : ℂ)).radius =
      ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin a).radius := by
  have hn (k : ℕ) :
      ‖(FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))).changeOrigin (a : ℂ) k‖ =
        ‖(FormalMultilinearSeries.ofScalars ℝ c).changeOrigin a k‖ := by
    simp only [FormalMultilinearSeries.norm_apply_eq_norm_coef,
      ofReal_changeOrigin_coeff c a ha, Complex.norm_real]
  apply le_antisymm <;> apply FormalMultilinearSeries.radius_le_of_le <;> intro n <;>
    rw [hn]


/-- Pringsheim's positive-real boundary singularity, for a scalar series with
nonnegative real coefficients and an actual analytic realization on its disk. -/
theorem nonnegative_series_not_analytic_at_radius (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hrad : (FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))).radius = ρ)
    (F : ℂ → ℂ)
    (hF : HasFPowerSeriesOnBall F
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))) 0 ρ) :
    ¬AnalyticAt ℂ F (ρ : ℂ) := by
  intro hFa
  obtain ⟨δ, hδ, hδF⟩ := hFa.exists_ball_analyticOnNhd
  let a : ℝ := max ((ρ : ℝ)/2) ((ρ : ℝ)-δ/4)
  have hρR : 0 < (ρ : ℝ) := hρ
  have ha0 : 0 < a := lt_of_lt_of_le (by linarith : 0 < (ρ : ℝ)/2) (le_max_left _ _)
  have haρ : a < ρ := max_lt (by linarith) (by linarith)
  have hρa : (ρ : ℝ) - a ≤ δ/4 := by
    have := le_max_right ((ρ : ℝ)/2) ((ρ : ℝ)-δ/4)
    dsimp [a]
    linarith
  let an : ℝ≥0 := ⟨a, ha0.le⟩
  let bn : ℝ≥0 := ⟨δ/3, by positivity⟩
  let dn : ℝ≥0 := ⟨δ/2, by positivity⟩
  have han : (an : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    rw [← ofReal_series_radius, hrad]
    exact_mod_cast haρ
  have hanorm : ‖a‖₊ = an := by
    apply NNReal.coe_injective
    change ‖a‖ = a
    exact abs_of_pos ha0
  have hana : (‖a‖₊ : ℝ≥0∞) <
      (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    rw [hanorm]
    exact han
  have hac : (‖(a : ℂ)‖₊ : ℝ≥0∞) < (ρ : ℝ≥0∞) := by
    rw [Complex.nnnorm_real, hanorm]
    exact_mod_cast haρ
  have hdisk : DifferentiableOn ℂ F (Metric.closedBall (a : ℂ) dn) := by
    intro z hz
    apply (hδF z ?_).differentiableAt.differentiableWithinAt
    apply lt_of_le_of_lt (dist_triangle z (a : ℂ) (ρ : ℂ))
    have hdist : dist (a : ℂ) (ρ : ℂ) = (ρ : ℝ) - a := by
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr haρ), neg_sub]
    rw [hdist]
    have hz' : dist z (a : ℂ) ≤ δ/2 := hz
    linarith
  have hdn : 0 < dn := by change 0 < δ/2; positivity
  have hC := hdisk.hasFPowerSeriesOnBall hdn
  have hS := (hF.changeOrigin hac).hasFPowerSeriesAt
  simp only [zero_add] at hS
  have hseries := hS.eq_formalMultilinearSeries hC.hasFPowerSeriesAt
  have hbn : (bn : ℝ≥0∞) <
      ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin a).radius := by
    rw [← ofReal_changeOrigin_radius c a hana, hseries]
    apply lt_of_lt_of_le _ hC.r_le
    exact_mod_cast (show δ/3 < δ/2 by linarith)
  have hbound := real_radius_ge_of_shift c hc an bn han hbn
  rw [← ofReal_series_radius, hrad] at hbound
  have hle : a + δ/3 ≤ (ρ : ℝ) := by exact_mod_cast hbound
  linarith



end WP.Analysis
