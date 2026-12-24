import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceTightness

/-! Exact equidistribution of vertex ranks using a uniform unit-time mark.
The extra distinguished vertex occupies the first cell. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

variable (n : ℕ)
local notation "N" => ((n + 1 : ℕ) : ℝ)

def uniformRank (t : I) : Fin (n + 1) :=
  ⟨min n ⌊N * t.val⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem measurable_uniformRank : Measurable (uniformRank n) := by
  have h : Measurable (fun t : I => min n ⌊N * t.val⌋₊) := by fun_prop
  apply measurable_to_countable'
  intro i
  rw [show uniformRank n ⁻¹' {i} = (fun t => (uniformRank n t).val) ⁻¹' {i.val} from
    Set.ext fun _ => Fin.ext_iff]
  exact h (measurableSet_singleton i.val)

def rankTime (i : Fin (n + 1)) : I :=
  ⟨i.val / N, div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity : 0 < N)).mpr (Nat.cast_le.mpr i.isLt.le)⟩

private def rightTime (i : Fin (n + 1)) : I :=
  ⟨(i.val + 1) / N, div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity : 0 < N)).mpr (by exact_mod_cast i.isLt)⟩

private theorem rank_mem (t : I) :
    t ∈ Icc (rankTime n (uniformRank n t)) (rightTime n (uniformRank n t)) := by
  have hn : 0 < N := by positivity
  let k := ⌊N * t.val⌋₊
  have hk : (k : ℝ) ≤ N * t.val := Nat.floor_le (mul_nonneg hn.le t.property.1)
  have hk' : N * t.val < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  change (↑(min n k) : ℝ) / N ≤ t.val ∧ t.val ≤ (↑(min n k) + 1 : ℝ) / N
  rw [div_le_iff₀' hn, le_div_iff₀' hn]
  refine ⟨(Nat.cast_le.mpr (min_le_right _ _)).trans hk, ?_⟩
  rcases le_total n k with h | h
  · rw [min_eq_left h, ← Nat.cast_succ]
    exact mul_le_of_le_one_right hn.le t.property.2
  · rw [min_eq_right h]
    exact hk'.le

private theorem rank_Ico (i : Fin (n + 1)) :
    Ico (rankTime n i) (rightTime n i) ⊆ uniformRank n ⁻¹' {i} := by
  intro t ht
  have hn : 0 < N := by positivity
  have h₁ : (i.val : ℝ) / N ≤ t.val := ht.1
  have h₂ : t.val < (i.val + 1 : ℝ) / N := ht.2
  have he : ⌊N * t.val⌋₊ = i.val :=
    (Nat.floor_eq_iff (mul_nonneg hn.le t.property.1)).mpr
      ⟨(div_le_iff₀' hn).mp h₁, (lt_div_iff₀' hn).mp h₂⟩
  apply Fin.ext
  exact (congrArg (min n) he).trans (min_eq_right (Nat.le_of_lt_succ i.isLt))

private theorem rank_width (i : Fin (n + 1)) :
    (rightTime n i : ℝ) - rankTime n i = 1 / N := by
  change (i.val + 1 : ℝ) / N - i.val / N = _
  rw [← sub_div, add_sub_cancel_left]

theorem uniformRank_map :
    (volume : Measure I).map (uniformRank n) = (PMF.uniformOfFintype (Fin (n + 1))).toMeasure := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (measurable_uniformRank _) (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
    Fintype.card_fin]
  have h : uniformRank n ⁻¹' {i} ⊆ Icc (rankTime n i) (rightTime n i) := by
    intro t ht
    obtain rfl : uniformRank n t = i := ht
    exact rank_mem n t
  have ha := measure_mono (μ := (volume : Measure I)) (rank_Ico n i)
  have hb := measure_mono (μ := (volume : Measure I)) h
  rw [unitInterval.volume_Ico, rank_width, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast] at ha
  rw [unitInterval.volume_Icc, rank_width, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast] at hb
  exact le_antisymm hb ha

theorem uniformRank_error (t : I) :
    dist (rankTime n (uniformRank n t)) t ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨h₁, h₂⟩ := rank_mem n t
  let i := uniformRank n t
  change |(rankTime n i : ℝ) - t| ≤ _
  change (rankTime n i : ℝ) ≤ t.val at h₁
  change t.val ≤ (rightTime n i : ℝ) at h₂
  rw [abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub, ← Nat.cast_succ, ← rank_width n i]
  linarith only [h₂]

def rankTimeLaw : ProbabilityMeasure I :=
  ⟨((PMF.uniformOfFintype (Fin (n + 1))).map (rankTime n)).toMeasure, inferInstance⟩

def unitTimeLaw : ProbabilityMeasure I := ⟨volume, inferInstance⟩

private theorem rankTimeLaw_eq :
    rankTimeLaw n = unitTimeLaw.map (rankTime n ∘ uniformRank n) := by
  apply ProbabilityMeasure.toMeasure_injective
  change _ = (volume : Measure I).map (rankTime n ∘ uniformRank n)
  rw [← Measure.map_map (measurable_of_countable _) (measurable_uniformRank _),
    uniformRank_map, PMF.toMeasure_map _ _ (measurable_of_countable _)]
  rfl

theorem rankTimeLaw_limit : Tendsto rankTimeLaw atTop (𝓝 unitTimeLaw) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g (n : ℕ) := rankTime n ∘ uniformRank n
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_of_countable _).comp (measurable_uniformRank _)
  have he (n : ℕ) : (∫ t, f t ∂(rankTimeLaw n : Measure I)) = ∫ t : I, f (g n t) := by
    rw [rankTimeLaw_eq, ProbabilityMeasure.toMeasure_map,
      integral_map (hg n).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (hg n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun t => f.norm_coe_le_norm _) ?_
  refine ae_of_all _ fun t => (f.continuous.tendsto t).comp ?_
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => uniformRank_error n t)
    tendsto_one_div_add_atTop_nhds_zero_nat

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
