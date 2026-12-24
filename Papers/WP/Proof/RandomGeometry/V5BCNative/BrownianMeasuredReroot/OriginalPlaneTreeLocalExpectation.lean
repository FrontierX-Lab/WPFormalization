import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalMissed

/-! The aggregate rate suffices. There is no independence or measurability
requirement for the exceptional events. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open Mark

variable (ν : Measure Observed) [IsProbabilityMeasure ν]

variable (A : ℝ) (k : ℕ)

def localMass (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ j), ν.real (localizedMissed A k j i)

private def localPenalty (b : ℝ) (j : ℕ) (ω : Observed) : ℝ :=
  (1 + ∑ i ∈ Finset.range (2 ^ j), (toMeasurable ν (localizedMissed A k j i)).indicator
    (fun _ => (1 : ℝ)) ω) * b ^ j

private theorem localPenalty_limit {b : ℝ} (hb : 0 ≤ b)
    (h : Tendsto (fun j : ℕ => (1 + localMass ν A k j) * b ^ j) atTop (𝓝 0)) :
    TendstoInMeasure ν (localPenalty ν A k b) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hlim := h.div_const ε
  rw [zero_div] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hlim
  let S (i : ℕ) := toMeasurable ν (localizedMissed A k j i)
  have hi (i : ℕ) (_ : i ∈ Finset.range (2 ^ j)) :
      Integrable ((S i).indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have hI : Integrable (localPenalty ν A k b j) ν :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum _ hi)).mul_const _
  have hpos (ω : Observed) : 0 ≤ localPenalty ν A k b j ω :=
    mul_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)) (pow_nonneg hb _)
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hpos _)]
  rw [le_div_iff₀ hε, mul_comm]
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpos) hI ε).trans
  unfold localPenalty
  rw [integral_mul_const, integral_add (integrable_const _) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi]
  simp only [integral_const, probReal_univ, one_smul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  rw [integral_indicator (measurableSet_toMeasurable _ _), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, measure_toMeasurable]
  exact le_rfl

theorem ae_local_cost {b : ℝ} (hb : 0 ≤ b)
    (h : Tendsto (fun j : ℕ => (1 + localMass ν A k j) * b ^ j) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂ν,
      Tendsto (fun j => (((localExceptions ω A k (ψ j)).card : ℝ) + 1) * b ^ ψ j)
        atTop (𝓝 0) := by
  classical
  obtain ⟨ψ, hs, ht⟩ := (localPenalty_limit ν A k hb h).exists_seq_tendsto_ae
  refine ⟨ψ, hs, ?_⟩
  filter_upwards [ht] with ω hω
  refine squeeze_zero (fun _ => by positivity) (fun j => ?_) hω
  unfold localPenalty localExceptions
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  rw [add_comm _ 1]
  apply add_le_add_right
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : ω ∈ localizedMissed A k (ψ j) i
  · rw [ite_eq_left he, indicator_of_mem (subset_toMeasurable _ _ he)]
  · rw [ite_eq_right he]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
