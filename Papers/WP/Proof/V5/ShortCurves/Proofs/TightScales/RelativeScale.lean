import Papers.WP.Proof.Tight.ConnectedOriginal

/-! Uniform source-saddle comparison without a density cap. The original
weighted logarithmic estimate controls the relative scale even at the critical
endpoint, where an absolute-scale continuity argument would be insufficient. -/

noncomputable section
namespace WP.V5.Stage1.ShortTightScales
open WP WP.TightConnected Filter Set
open scoped Topology

lemma saddle_scale_dominates_uniformly :
    ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      tightScale ((n : ℝ) / g) ≤
        2 * tightParameterScale (inverseY (connectedSaddle g n)) := by
  have ht : Tendsto (fun g : ℕ => Real.exp ((36 : ℝ) / g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_natCast_atTop_atTop.const_div_atTop (36 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨max N 3, ?_⟩
  intro g hg n hn
  have hg3 : 3 ≤ g := le_trans (le_max_right _ _) hg
  have hs := (connectedSaddle_spec g n (by omega) hn).1
  have ha : 0 < tightParameterScale (inverseY (connectedSaddle g n)) :=
    tightParameterScale_pos _ (inverseY_branch _ ⟨hs.1.le, hs.2⟩).1
  have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
  have hlog := (abs_le.mp (connectedSaddle_scale_log_bound g n hg3 hn)).1
  have hd : Real.log (tightScale ((n : ℝ) / g)) -
      Real.log (tightParameterScale (inverseY (connectedSaddle g n))) ≤ 36 / (g : ℝ) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hd
  rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha] at hexp
  exact (div_le_iff₀ ha).mp (hexp.trans (hN g (le_trans (le_max_left _ _) hg)).le)

lemma complexity_zero_cast (g : ℕ) (hg : 2 ≤ g) :
    (complexity g 0 : ℝ) = 2 * (g : ℝ) - 2 := by
  unfold complexity
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

lemma fixed_reference_scale_dominates (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ g : ℕ in atTop,
      tightScale ((n : ℝ) / g) ≤
        2 * tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) := by
  have ht := tight_connected_original_bounded_scale (fun g : ℕ => g) tendsto_id n c hc
  have he := ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with g hratio hg
  rw [complexity_zero_cast g hg] at hratio
  have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
  have hh := (lt_div_iff₀ hb).mp hratio
  linarith

end WP.V5.Stage1.ShortTightScales
