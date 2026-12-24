import Papers.WP.Proof.Local.AngularDurationMoment

/-! Almost sure stabilization and a square-integrable bound independent of truncation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory
open WP.V5.Brownian.SpineCut
open OrdinaryOffspring

def stoppedReward (e : ℝ) (ω : Trajectory) :=
  ∑ i ∈ Finset.range (cutLength ω), angularStep e (ω i)

theorem measurable_range_sum {α : Type} [MeasurableSpace α] (N : α → ℕ)
    (hN : Measurable N) (f : ℕ → α → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun w => ∑ i ∈ Finset.range (N w), f i w) := by
  let g : ℕ × α → ℝ := fun p => ∑ i ∈ Finset.range p.1, f i p.2
  have hm : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_fun_sum (Finset.range n) (fun i _ => hf i)
  exact hm.comp (hN.prodMk measurable_id)

theorem measurable_stoppedReward {e : ℝ} (he : 0 < e) : Measurable (stoppedReward e) :=
  measurable_range_sum cutLength measurable_cutLength (fun i ω => angularStep e (ω i))
    (fun i => (measurable_angularStep he).comp (measurable_pi_apply i))

theorem truncatedReward_eq_stopped (e : ℝ) (w : Spine halfType.val) {k : ℕ}
    (hk : w.val ∈ earliestCutEvent k) {n : ℕ} (hn : k < n) :
    truncatedReward e n w.val = stoppedReward e w.val := by
  rw [stoppedReward,cutLength_at_cut w.val k hk]
  exact truncatedReward_stable e k n w.val (fun i => ⟨_,w.property i⟩) hk hn

theorem truncatedReward_duration_bound {e C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ∀ ω, |truncatedReward e n ω| ≤ (n+1 : ℝ)*C)
    (n : ℕ) (w : Spine halfType.val) {k : ℕ} (hk : w.val ∈ earliestCutEvent k) :
    |truncatedReward e n w.val| ≤ 2*C*(cutLength w.val : ℝ) := by
  rcases lt_or_ge k n with hn | hn
  · rw [truncatedReward_eq_stopped e w hk hn,
      ← truncatedReward_eq_stopped e w hk (Nat.lt_succ_self k),cutLength_at_cut w.val k hk]
    refine (hb _ _).trans ?_
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hC]
  · rw [cutLength_at_cut w.val k hk]
    refine (hb _ _).trans ?_
    push_cast
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n : ℝ) ≤ k) hC
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hC]

theorem stoppedReward_second_tendsto (S : SourceFamily) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n : ℕ => truncatedSecond S e (2*n) halfType) atTop
      (𝓝 (∫ ω, stoppedReward e ω ^ 2 ∂sourceKernel S halfType)) := by
  obtain ⟨C,hC,hb⟩ := truncatedReward_bound he
  let T := S halfType
  have hm := (measurable_stoppedReward he).pow_const 2
  have ht : (∫ ω, stoppedReward e ω ^ 2 ∂sourceKernel S halfType) =
      ∫ w, stoppedReward e w.val ^ 2 ∂T.probability :=
    integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable
  simp_rw [truncatedSecond_spine S he,ht]
  have hl : Measurable (fun ω => (cutLength ω : ℝ)) :=
    (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp measurable_cutLength
  have hi : Integrable (fun w => (cutLength w.val : ℝ) ^ 2) T.probability :=
    (integrable_map_measure (hl.pow_const 2).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp (cutLength_moment S 2)
  refine tendsto_integral_of_dominated_convergence
    (fun w => (2*C)^2 * (cutLength w.val : ℝ)^2)
    (fun n => (((measurable_truncatedReward he (2*n)).comp measurable_subtype_coe).pow_const
      2).aestronglyMeasurable) (hi.const_mul _) ?_ ?_
  · intro n
    filter_upwards [spine_ae_earliest halfType T] with w hw
    obtain ⟨k,hk⟩ := hw
    rw [Real.norm_eq_abs,abs_pow,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (truncatedReward_duration_bound hC hb _ w hk) _
  · filter_upwards [spine_ae_earliest halfType T] with w hw
    obtain ⟨k,hk⟩ := hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [truncatedReward_eq_stopped e w hk (show k < 2*n by omega)]

theorem stoppedReward_second (S : SourceFamily) {e : ℝ} (he : 0 < e) :
    (∫ ω, stoppedReward e ω ^ 2 ∂sourceKernel S halfType) =
      2 * angularEnergy e / J0 (firstJ₀Zero / 2) ^ 2 :=
  tendsto_nhds_unique (stoppedReward_second_tendsto S he) (half_truncated_limit S he)

end WP.V5.Brownian.BC.StationaryLabelPair
