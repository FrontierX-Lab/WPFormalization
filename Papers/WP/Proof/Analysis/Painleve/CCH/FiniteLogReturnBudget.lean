import Papers.WP.Proof.Analysis.Painleve.CCH.ActualNearZeroR1Entrance

/-! Finite logarithmic time budgets for the actual return construction. -/
noncomputable section
namespace WP.Analysis.PainleveFiniteBulk
open Complex Set Filter Metric MeasureTheory
open PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix
open PainleveCriticalSegment PainleveNativeElliptic PainleveNote9FullDomain
open PainleveBorel PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open scoped Topology

lemma inverse_sqrt_successor_bound (k : ℕ) :
    1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
  have h₀ := Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity)
  have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
  have hp : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_iff₀ hp).mpr
  nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))]

lemma finite_inverse_sqrt_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, 1 / Real.sqrt ((k : ℝ) + 1)) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ 2 * Real.sqrt (m : ℝ) +
            2 * (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)) :=
          add_le_add ih (inverse_sqrt_successor_bound m)
        _ = _ := by push_cast; ring

lemma log_le_twice_sqrt {z : ℝ} (hz : 0 < z) : Real.log z ≤ 2 * Real.sqrt z := by
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz)
  rw [Real.log_sqrt hz.le] at hh
  linarith

set_option maxHeartbeats 800000 in
-- A genuine telescoping square-root estimate controls every finite logarithmic prefix.
theorem finite_log_return_budget {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 + Real.log (ρ / ((k : ℝ) + 1)))) ≤
      (m : ℝ) + 4 * Real.sqrt ρ * Real.sqrt (m : ℝ) := by
  have hpoint (k : ℕ) : Real.log (ρ / ((k : ℝ) + 1)) ≤
      2 * Real.sqrt ρ * (1 / Real.sqrt ((k : ℝ) + 1)) := by
    have hp : 0 < ρ / ((k : ℝ) + 1) := by positivity
    exact (log_le_twice_sqrt hp).trans_eq (by rw [Real.sqrt_div hρ.le]; ring)
  calc
    _ ≤ ∑ k ∈ Finset.range m,
        (1 + 2 * Real.sqrt ρ * (1 / Real.sqrt ((k : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro k _
      exact add_le_add (le_refl _) (hpoint k)
    _ = (m : ℝ) + 2 * Real.sqrt ρ *
        (∑ k ∈ Finset.range m, 1 / Real.sqrt ((k : ℝ) + 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ (m : ℝ) + 2 * Real.sqrt ρ * (2 * Real.sqrt (m : ℝ)) := by
      gcongr
      exact finite_inverse_sqrt_sum m
    _ = _ := by ring

lemma finite_log_return_scaled_budget {ρ ζ : ℝ} (hρ : 0 < ρ) (hζ : 0 ≤ ζ)
    (m : ℕ) (hm : (m : ℝ) ≤ 2 * ζ * ρ) :
    (∑ k ∈ Finset.range m, (1 + Real.log (ρ / ((k : ℝ) + 1)))) ≤
      (2 * ζ + 4 * Real.sqrt (2 * ζ)) * ρ := by
  have hsqrt := Real.sqrt_le_sqrt hm
  calc
    _ ≤ (m : ℝ) + 4 * Real.sqrt ρ * Real.sqrt (m : ℝ) := finite_log_return_budget hρ m
    _ ≤ 2 * ζ * ρ + 4 * Real.sqrt ρ * Real.sqrt (2 * ζ * ρ) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * ζ)]
      have hs := Real.sq_sqrt hρ.le
      calc
        _ = 2 * ζ * ρ + 4 * Real.sqrt (2 * ζ) * Real.sqrt ρ ^ 2 := by ring
        _ = _ := by rw [hs]; ring

lemma cumulative_step_norm (X : ℕ → ℂ) (m : ℕ) :
    ‖X m - X 0‖ ≤ ∑ k ∈ Finset.range m, ‖X (k + 1) - X k‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have he : X (m + 1) - X 0 = (X m - X 0) + (X (m + 1) - X m) := by ring
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add ih (le_refl _))

lemma cumulative_log_step_norm (X : ℕ → ℂ) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (m : ℕ) (hstep : ∀ k < m,
      ‖X (k + 1) - X k‖ ≤ C * (1 + Real.log (ρ / ((k : ℝ) + 1)))) :
    ‖X m - X 0‖ ≤ C * ((m : ℝ) + 4 * Real.sqrt ρ * Real.sqrt (m : ℝ)) := by
  apply (cumulative_step_norm X m).trans
  calc
    _ ≤ ∑ k ∈ Finset.range m, C * (1 + Real.log (ρ / ((k : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hstep k (Finset.mem_range.mp hk)
    _ = C * (∑ k ∈ Finset.range m, (1 + Real.log (ρ / ((k : ℝ) + 1)))) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_log_return_budget hρ m) hC

lemma small_height_phase_budget {C β η : ℝ} (_hC : 0 < C) (hβ : 0 < β) (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ 8 * ζ ≤ η ∧ ζ ≤ 1 / 16 ∧
      C * (2 * ζ + 4 * Real.sqrt (2 * ζ)) ≤ β := by
  have ht : Tendsto (fun ζ : ℝ => C * (2 * ζ + 4 * Real.sqrt (2 * ζ)))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ζ : ℝ => C * (2 * ζ + 4 * Real.sqrt (2 * ζ))) := by fun_prop
    simpa using hc.tendsto 0
  have hb := Metric.tendsto_nhds_nhds.mp ht β hβ
  obtain ⟨δ, hδ, hδbound⟩ := hb
  let ζ := min (η / 8) (min (1 / 16) (δ / 2))
  have hζ : 0 < ζ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  refine ⟨ζ, hζ, ?_, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  · have hh : ζ ≤ η / 8 := min_le_left _ _
    linarith
  · have hh : dist ζ 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hζ]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have hf := hδbound hh
    rw [dist_zero_right, Real.norm_eq_abs] at hf
    exact (le_abs_self _).trans hf.le


lemma bulk_phase_stability {x y : ℂ} (hIm : x.im < 0)
    (hphase : |x.re| ≤ (1 / 4000 : ℝ) * (-x.im))
    (hdisp : ‖y - x‖ ≤ ‖x‖ / 100000) :
    y.im < 0 ∧ |y.re| ≤ (1 / 1000 : ℝ) * (-y.im) ∧
      ‖x‖ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ‖x‖ := by
  have hx : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, Complex.zero_im] at hIm
    exact (lt_irrefl 0) hIm
  have hn := Complex.norm_le_abs_re_add_abs_im x
  rw [abs_of_neg hIm] at hn
  have hi := abs_le.mp ((Complex.abs_im_le_norm (y - x)).trans hdisp)
  simp only [Complex.sub_im] at hi
  have hr : |y.re| ≤ |x.re| + ‖y - x‖ := by
    have he : y.re = x.re + (y - x).re := by simp
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) (Complex.abs_re_le_norm _))
  have hnormlo := norm_sub_norm_le x y
  rw [norm_sub_rev] at hnormlo
  have he : y = x + (y - x) := by ring
  have hnormup : ‖y‖ ≤ ‖x‖ + ‖y - x‖ :=
    (congrArg norm he).trans_le (norm_add_le _ _)
  exact ⟨by linarith [hi.2], by nlinarith [hi.1], by linarith, by linarith⟩

def bulkHorizon (ζ ρ : ℝ) : ℕ := Nat.ceil (ζ * ρ) + 1

lemma bulkHorizon_bounds {ζ ρ : ℝ} (hζ : 0 < ζ) (hρ : 2 / ζ ≤ ρ) :
    1 ≤ bulkHorizon ζ ρ ∧ ζ * ρ < (bulkHorizon ζ ρ : ℝ) ∧
      (bulkHorizon ζ ρ : ℝ) ≤ 2 * ζ * ρ := by
  have hrp : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hprod : 2 ≤ ζ * ρ := (div_le_iff₀ hζ).mp hρ |>.trans_eq (by ring)
  have hceil := Nat.le_ceil (ζ * ρ)
  have hceilup := Nat.ceil_lt_add_one (show 0 ≤ ζ * ρ by positivity)
  refine ⟨Nat.le_add_left 1 _, ?_, ?_⟩
  · unfold bulkHorizon
    push_cast
    linarith
  · unfold bulkHorizon
    push_cast
    linarith

lemma bulk_log_step_nonnegative {ζ ρ : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    (hρ : 2 / ζ ≤ ρ) {k : ℕ} (hk : k < bulkHorizon ζ ρ) :
    0 ≤ 1 + Real.log (ρ / ((k : ℝ) + 1)) := by
  have hrp : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hb := (bulkHorizon_bounds hζ hρ).2.2
  have hk' : (k : ℝ) + 1 ≤ (bulkHorizon ζ ρ : ℝ) := by exact_mod_cast hk
  have hle : (k : ℝ) + 1 ≤ ρ := by nlinarith [mul_le_mul_of_nonneg_right hζsmall hrp.le]
  have hh : 1 ≤ ρ / ((k : ℝ) + 1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith [Real.log_nonneg hh]

end WP.Analysis.PainleveFiniteBulk
