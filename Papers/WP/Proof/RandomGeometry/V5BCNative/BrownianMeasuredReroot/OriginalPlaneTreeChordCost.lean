import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCanonicalComparison

/-! The aggregate rate suffices. There is no independence or measurability
requirement for the exceptional events. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open LimitComparison

variable (ν : Measure Observation) [IsProbabilityMeasure ν]

variable (A : ℝ) (k : ℕ)

def canonicalMass (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ j), ν.real (canonicalMiss A k j i)

private def chordPenalty (b : ℝ) (j : ℕ) (ω : Observation) : ℝ :=
  (1 + ∑ i ∈ Finset.range (2 ^ j), (toMeasurable ν (canonicalMiss A k j i)).indicator
    (fun _ => (1 : ℝ)) ω) * b ^ j

private theorem chordPenalty_limit {b : ℝ} (hb : 0 ≤ b)
    (h : Tendsto (fun j : ℕ => (1 + canonicalMass ν A k j) * b ^ j) atTop (𝓝 0)) :
    TendstoInMeasure ν (chordPenalty ν A k b) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hlim := h.div_const ε
  rw [zero_div] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hlim
  let S (i : ℕ) := toMeasurable ν (canonicalMiss A k j i)
  have hi (i : ℕ) (_ : i ∈ Finset.range (2 ^ j)) :
      Integrable ((S i).indicator (fun _ => (1 : ℝ))) ν :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have hI : Integrable (chordPenalty ν A k b j) ν :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum _ hi)).mul_const _
  have hpos (ω : Observation) : 0 ≤ chordPenalty ν A k b j ω :=
    mul_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)) (pow_nonneg hb _)
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hpos _)]
  rw [le_div_iff₀ hε, mul_comm]
  apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hpos) hI ε).trans
  unfold chordPenalty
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

theorem ae_chord_cost {b : ℝ} (hb : 0 ≤ b)
    (h : Tendsto (fun j : ℕ => (1 + canonicalMass ν A k j) * b ^ j) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂ν,
      Tendsto (fun j => (((canonicalExceptions ω A k (ψ j)).card : ℝ) + 1) * b ^ ψ j)
        atTop (𝓝 0) := by
  classical
  obtain ⟨ψ, hs, ht⟩ := (chordPenalty_limit ν A k hb h).exists_seq_tendsto_ae
  refine ⟨ψ, hs, ?_⟩
  filter_upwards [ht] with ω hω
  refine squeeze_zero (fun _ => by positivity) (fun j => ?_) hω
  unfold chordPenalty canonicalExceptions
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
  rw [add_comm _ 1]
  apply add_le_add_right
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : ω ∈ canonicalMiss A k (ψ j) i
  · rw [ite_eq_left he, indicator_of_mem (subset_toMeasurable _ _ he)]
  · rw [ite_eq_right he]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem ae_chord_budget {K c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ᶠ j : ℕ in atTop, canonicalMass ν A k j ≤ K * (2 * c) ^ j) :
    ∃ (b : ℝ) (ψ : ℕ → ℕ), 1 / 2 < b ∧ StrictMono ψ ∧ ∀ᵐ q ∂ν,
      Tendsto (fun j => (2 + (canonicalExceptions q A k (ψ j)).card +
        2 ^ ψ j * (3 / 4) ^ ψ j) * b ^ ψ j) atTop (𝓝 0) := by
  let d := max c (3 / 4)
  obtain ⟨b, hb, ht⟩ := choose_mesh_rate (show 0 ≤ d from hc.trans (le_max_left _ _))
    (max_lt hc' (by norm_num))
  have hb' : 0 < b := by linarith
  have hcost : Tendsto (fun j : ℕ => (1 + canonicalMass ν A k j) * b ^ j)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (ht |K|)
    · filter_upwards with j
      exact mul_nonneg (add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ => measureReal_nonneg)) (by positivity)
    filter_upwards [h] with j hj
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb'.le _)
    apply add_le_add_right
    push_cast
    rw [show (2 : ℝ) ^ j * (|K| * d ^ j) = |K| * (2 * d) ^ j by rw [mul_pow]; ring]
    refine hj.trans ?_
    gcongr
    · exact le_abs_self _
    exact le_max_left _ _
  have hround : Tendsto (fun j : ℕ => (1 + 2 ^ j * (3 / 4) ^ j) * b ^ j)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun j => ?_) (ht 1)
    push_cast
    rw [one_mul]
    gcongr
    exact le_max_right _ _
  obtain ⟨ψ, hs, he⟩ := ae_chord_cost ν A k hb'.le hcost
  refine ⟨b, ψ, hb, hs, ?_⟩
  filter_upwards [he] with q hq
  have hlim := hq.add (hround.comp hs.tendsto_atTop)
  rw [add_zero] at hlim
  apply hlim.congr
  intro j
  dsimp
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
