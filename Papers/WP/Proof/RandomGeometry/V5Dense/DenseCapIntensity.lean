import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapFirstMoment
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The first intensity in (18.5) for the original Weil–Petersson
cap process on score windows and bounded mark intervals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory ProbabilityTheory WP.External WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.EndpointWaists
open scoped Topology ENNReal

/-- The Gamma factor has the literal paper density in (18.5). -/
theorem capMarkGammaLaw_pdf (v : ℝ) (hv : 0 ≤ v) :
    gammaPDF (1/2) 1 v = ENNReal.ofReal
      (v ^ (-1/2 : ℝ) * Real.exp (-v) / Real.sqrt Real.pi) := by
  rw [gammaPDF_of_nonneg hv, Real.Gamma_one_half_eq]
  simp only [Real.one_rpow, one_mul, show (1/2 : ℝ)-1 = -1/2 by norm_num]
  congr 1
  ring

private def expMarkRealLaw (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (μ.map expNegMark).map (Subtype.val : Icc (0 : ℝ) 1 → ℝ)

private theorem expMarkRealLaw_eq (μ : ProbabilityMeasure ℝ) :
    (expMarkRealLaw μ : Measure ℝ) =
      (μ : Measure ℝ).map (fun v => Real.exp (-max v 0)) := by
  unfold expMarkRealLaw
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map continuous_subtype_val.measurable expNegMark_continuous.measurable]
  rfl

private theorem continuous_real_mark_map : Continuous (fun v : ℝ => Real.exp (-max v 0)) :=
  continuous_subtype_val.comp expNegMark_continuous

private theorem expMarkRealLaw_interval (μ : ProbabilityMeasure ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    (expMarkRealLaw μ : Measure ℝ) (Ico (Real.exp (-b)) (Real.exp (-a))) =
      (μ : Measure ℝ) (Ioc a b) := by
  rw [expMarkRealLaw_eq, Measure.map_apply continuous_real_mark_map.measurable measurableSet_Ico]
  congr 1
  ext v
  simp only [Set.mem_preimage, mem_Ico, mem_Ioc, Real.exp_le_exp, Real.exp_lt_exp,
    neg_le_neg_iff, neg_lt_neg_iff, max_le_iff, lt_max_iff, not_lt.mpr ha, or_false]
  constructor
  · exact fun h => ⟨h.2, h.1.1⟩
  · exact fun h => ⟨⟨h.2, ha.trans h.1.le |>.trans h.2⟩, h.1⟩

private theorem capMarkGammaLaw_neg_null :
    (capMarkGammaLaw : Measure ℝ) (Iic 0) = 0 := by
  have h := ae_iff.mp capMarkGammaLaw_ae_pos
  have hset : {v : ℝ | ¬0 < v} = Iic 0 := by ext v; exact not_lt
  rwa [hset] at h

private theorem gamma_exp_singleton_null (a : ℝ) (_ha : 0 ≤ a) :
    (expMarkRealLaw capMarkGammaLaw : Measure ℝ) {Real.exp (-a)} = 0 := by
  rw [expMarkRealLaw_eq, Measure.map_apply continuous_real_mark_map.measurable
    (measurableSet_singleton _)]
  have hsub : (fun v => Real.exp (-max v 0)) ⁻¹' ({Real.exp (-a)} : Set ℝ) ⊆
      Iic 0 ∪ ({a} : Set ℝ) := by
    intro v hv
    by_cases h : v ≤ 0
    · exact Or.inl h
    · right
      have he : Real.exp (-max v 0) = Real.exp (-a) := Set.mem_singleton_iff.mp hv
      rw [max_eq_left (le_of_lt (not_le.mp h))] at he
      exact Set.mem_singleton_iff.mpr (neg_injective (Real.exp_injective he))
  have hsingle : (capMarkGammaLaw : Measure ℝ) {a} = 0 := by
    exact withDensity_absolutelyContinuous (volume : Measure ℝ) _
      (measure_singleton a)
  exact measure_mono_null hsub (measure_union_null capMarkGammaLaw_neg_null hsingle)

/-- The original normalized mark law converges on every bounded
continuity interval (Ioc(a,b)) in the nonnegative mark range. -/
theorem denseCapMark_law_interval_tendsto (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun g => (capMarkLaw P g (n g) : Measure ℝ).real (Ioc a b))
      atTop (𝓝 ((capMarkGammaLaw : Measure ℝ).real (Ioc a b))) := by
  have ht : Tendsto (fun g => expMarkRealLaw (capMarkLaw P g (n g))) atTop
      (𝓝 (expMarkRealLaw capMarkGammaLaw)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (denseCapMark_compact_law_tendsto P n hn) continuous_subtype_val
  let A := Ico (Real.exp (-b)) (Real.exp (-a))
  have hfront : (expMarkRealLaw capMarkGammaLaw : Measure ℝ) (frontier A) = 0 := by
    unfold A
    rw [frontier_Ico (Real.exp_lt_exp.mpr (neg_lt_neg hab)), ← Set.singleton_union]
    exact measure_union_null (gamma_exp_singleton_null b (ha.trans hab.le))
      (gamma_exp_singleton_null a ha)
  have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht hfront
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top (expMarkRealLaw capMarkGammaLaw : Measure ℝ)
    A)).tendsto.comp hprob
  simpa only [Function.comp_def, A, expMarkRealLaw_interval _ ha, measureReal_def] using hreal

private theorem capMarkLaw_interval_feasible_eq (P : PsiTheory) (g n : ℕ) (a b : ℝ)
    (hx : primitiveSaddleX g n ∈ Ico (0 : ℝ) xCritical)
    (hS : ∀ u : ℕ, (u : ℝ) ≤ b / denseEpsilon g n → u ≤ n - 1)
    (hε : 0 < denseEpsilon g n) :
    (capMarkLaw P g n : Measure ℝ).real (Ioc a b) = capScoreMarkMass P g n (Ioc a b) := by
  let x := primitiveSaddleX g n
  let p : PMF ℕ := ⟨_, capMarkPMF_hasSum P hx⟩
  let f := fun j : ℕ => denseEpsilon g n * ((j : ℝ)+1)
  have hset : f ⁻¹' Ioc a b = (capScoreMarkIndices g n (Ioc a b) : Set ℕ) := by
    ext j
    have hm : capMark g n (j+2) = f j := by unfold capMark f; push_cast; ring
    simp only [Set.mem_preimage, Finset.mem_coe, capScoreMarkIndices, Finset.mem_filter,
      hm, Finset.mem_range]
    refine ⟨fun hj => ⟨?_, hj⟩, fun hj => hj.2⟩
    have hle : ((j+1 : ℕ) : ℝ) ≤ b/denseEpsilon g n := by
      apply (le_div_iff₀ hε).mpr
      simpa only [Nat.cast_add, Nat.cast_one, f, mul_comm] using hj.2
    have h := hS (j+1) hle
    omega
  unfold capMarkLaw
  rw [dite_eq_left hx]
  change (p.toMeasure.map f).real (Ioc a b) = _
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Ioc, hset,
    PMF.toMeasure_apply_finset]
  unfold capScoreMarkMass
  have hW := denseCapMarkWeight_nonneg P hx
  change (∑ j ∈ capScoreMarkIndices g n (Ioc a b), ENNReal.ofReal (denseCapMarkWeight P x j)).toReal = _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hW j)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => hW j))

/-- The original windows have feasible cusp types eventually, so their
actual finite mark sums tend to the mark factor of the intensity. -/
theorem denseCap_markMass_interval_tendsto (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun g => capScoreMarkMass P g (n g) (Ioc a b)) atTop
      (𝓝 ((capMarkGammaLaw : Measure ℝ).real (Ioc a b))) := by
  apply (denseCapMark_law_interval_tendsto P n hn a b ha hab).congr'
  filter_upwards [dense_window_data n hn b] with g hg
  obtain ⟨hg, hng, hε, _, hshift⟩ := hg
  have hx := (dense_parameters_positive P g (n g) hg hng).1
  exact capMarkLaw_interval_feasible_eq P g (n g) a b ⟨hx.1.le,hx.2⟩ hshift hε

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
/-- The exact first intensity of the original capped score-prefix counts
in a bounded mark window, in the hypotheses of Lemma 18.2. -/
theorem original_cap_score_prefix_mean_tendsto (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      (capScoreCount H X t (Ioc a b) : ℝ) ∂wpProbability G g (n g)) atTop
      (𝓝 (t^2 * (capMarkGammaLaw : Measure ℝ).real (Ioc a b))) := by
  have ht₁ := original_cap_score_first_moment_difference H T MI n hn hsub t b ht
    (Ioc a b) Ioc_subset_Iic_self
  have ht₂ := (denseCap_markMass_interval_tendsto P n hn a b ha hab).const_mul (t^2)
  have h := ht₁.add ht₂
  simpa [sub_add_cancel] using h

include T MI in
/-- The original WP rectangle mean is the mass of the paper's product
intensity (2t\,dt\otimes\mathrm{Gamma}(1/2,1)). -/
theorem original_cap_score_rectangle_mean_tendsto (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (s t a b : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      (capScoreCount H X t (Ioc a b) : ℝ) - (capScoreCount H X s (Ioc a b) : ℝ)
        ∂wpProbability G g (n g)) atTop
      (𝓝 ((t^2-s^2) * (capMarkGammaLaw : Measure ℝ).real (Ioc a b))) := by
  have h := (original_cap_score_prefix_mean_tendsto H T MI n hn hsub t a b
    (hs.trans hst) ha hab).sub (original_cap_score_prefix_mean_tendsto H T MI n hn hsub
      s a b hs ha hab)
  rw [← sub_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
  exact (integral_sub (capScoreCount_integrable H T MI hg t (Ioc a b))
    (capScoreCount_integrable H T MI hg s (Ioc a b))).symm

end WP.V5.DenseCapCount
