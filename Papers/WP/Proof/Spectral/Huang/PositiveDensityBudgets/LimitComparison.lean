import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit

/-! A fixed-degree limsup transfers to the same physical limit for every approximation. -/

noncomputable section
set_option autoImplicit false
universe u

namespace WP.V5.Spectral.PositiveDensityLimit

open MeasureTheory Filter
open scoped Topology

/-- Under L¹ convergence, the absolute error relative to a different constant
converges in mean to the distance between the two constants. -/
theorem integral_error_tendsto_distance {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (hZ : ∀ᶠ i in atTop, Integrable (Z i) (μ i)) (m a : ℝ)
    (hL1 : Tendsto (fun i => ∫ x, |Z i x - m| ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, |Z i x - a| ∂μ i) atTop (𝓝 |a - m|) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hprob, hZ, (tendsto_order.mp hL1).2 ε hε] with i hpi hi he
  let : IsProbabilityMeasure (μ i) := hpi
  have hlo := integral_constant_distance_le μ Z i hi a m
  have hup : (∫ x, |Z i x - a| ∂μ i) ≤ (∫ x, |Z i x - m| ∂μ i) + |a - m| := by
    calc
      _ ≤ ∫ x, |Z i x - m| + |a - m| ∂μ i := by
        apply integral_mono (hi.sub (integrable_const a)).abs
          ((hi.sub (integrable_const m)).abs.add (integrable_const _))
        intro x
        simpa only [Pi.add_apply, Pi.sub_apply, abs_sub_comm m a] using abs_sub_le (Z i x) m a
      _ = _ := by
        have hm : Integrable (fun x => |Z i x - m|) (μ i) := (hi.sub (integrable_const m)).abs
        rw [integral_add hm (integrable_const |a - m|)]
        simp only [integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The order-four estimate suffices, even if it is only eventually valid. -/
theorem weighted_error_of_rapid_decay (δ : ℕ → ℝ) (hδ : ∀ᶠ Q in atTop, 0 ≤ δ Q)
    (hrapid : ∃ K : ℝ, ∀ᶠ Q : ℕ in atTop, δ Q ≤ K / (Q : ℝ) ^ 4) :
    Tendsto (fun Q : ℕ => (1 + (Q : ℝ) ^ 2) * δ Q) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hrapid
  let d : ℕ → ℝ := fun Q => max 1 K / (Q : ℝ) ^ 4
  have h := quadratic_rapid_error_tendsto d (fun _ => by unfold d; positivity)
    ⟨max 1 K, le_max_left _ _, fun _ _ => le_rfl⟩
  apply squeeze_zero' ?_ ?_ h
  · filter_upwards [hδ] with Q h0
    exact mul_nonneg (by positivity) h0
  · filter_upwards [hK] with Q hQ
    exact mul_le_mul_of_nonneg_left
      (hQ.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))) (by positivity)

/-- The inner limit keeps the approximation degree fixed. The outer limit
therefore follows from any errors for which the quadratic loss tends to zero. -/
theorem common_limit_of_transfer {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (hZ : ∀ᶠ i in atTop, Integrable (Z i) (μ i)) (m : ℝ)
    (hL1 : Tendsto (fun i => ∫ x, |Z i x - m| ∂μ i) atTop (𝓝 0))
    (a δ : ℕ → ℝ)
    (hδ : Tendsto (fun Q : ℕ => (1 + (Q : ℝ) ^ 2) * δ Q) atTop (𝓝 0))
    (C c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ Q in atTop, Filter.limsup (fun i => ∫ x, |Z i x - a Q| ∂μ i) atTop ≤
      C * ((1 + (Q : ℝ) ^ 2) * δ Q + Real.exp (-c * (Q : ℝ)))) :
    Tendsto a atTop (𝓝 m) := by
  have hex : Tendsto (fun Q : ℕ => Real.exp (-c * (Q : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  have hub := (hδ.add hex).const_mul C
  simp only [zero_add, mul_zero] at hub
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub)
  filter_upwards [h] with Q hQ
  rw [(integral_error_tendsto_distance μ Z hprob hZ m (a Q) hL1).limsup_eq] at hQ
  simpa only [Real.norm_eq_abs] using hQ

end WP.V5.Spectral.PositiveDensityLimit
