import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Tightness and convergence for probability laws Cauchy in the actual Lévy–Prokhorov metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry.Sampling

variable {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompleteSpace Z] [SecondCountableTopology Z]
  (μ : ℕ → ProbabilityMeasure Z)
  (hc : CauchySeq (fun n => LevyProkhorov.ofMeasure (μ n)))

include hc in
theorem lp_neighborhood {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Z, IsCompact K ∧ ∀ n, (μ n : Measure Z) (cthickening δ K)ᶜ ≤ ε := by
  let r := min (ENNReal.ofReal δ) (ε / 2)
  have hr : 0 < r := lt_min (ENNReal.ofReal_pos.mpr hδ) (ENNReal.half_pos hε.ne')
  obtain ⟨N,hN⟩ := EMetric.cauchySeq_iff.mp hc r hr
  have ht := isTightMeasureSet_of_isCompact_closure
    (((finite_Iic N).image μ).isCompact.closure)
  obtain ⟨K,hK,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ε / 2) (ENNReal.half_pos hε.ne')
  have hpre (n : ℕ) (hn : n ≤ N) : (μ n : Measure Z) Kᶜ ≤ ε / 2 :=
    h _ ⟨μ n,⟨n,hn,rfl⟩,rfl⟩
  refine ⟨K,hK,fun n => ?_⟩
  rcases le_total n N with hn|hn
  · exact (measure_mono (compl_subset_compl.mpr (self_subset_cthickening K))).trans
      ((hpre n hn).trans ENNReal.half_le_self)
  have hd : levyProkhorovEDist (μ n : Measure Z) (μ N : Measure Z) < r :=
    hN n hn N le_rfl
  have hs : thickening r.toReal (cthickening δ K)ᶜ ⊆ Kᶜ := by
    intro x hx hxK
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    apply hy
    exact mem_cthickening_of_dist_le y x δ K hxK (by
      rw [dist_comm]
      exact hxy.le.trans (ENNReal.toReal_le_of_le_ofReal hδ.le (min_le_left _ _)))
  refine (left_measure_le_of_levyProkhorovEDist_lt hd
    ((isClosed_cthickening (δ := δ) (E := K)).measurableSet.compl)).trans ?_
  exact (add_le_add ((measure_mono hs).trans (hpre N le_rfl)) (min_le_right _ _)).trans
    (ENNReal.add_halves ε).le

include hc in
theorem lp_tight : IsTightMeasureSet {ν : Measure Z |
    ∃ ρ ∈ range μ, (ρ : Measure Z) = ν} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨v,hv,hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose K hK h using fun n => lp_neighborhood μ hc (hu n) (ENNReal.coe_pos.mpr (hv n))
  let C := ⋂ n, cthickening (u n) (K n)
  refine ⟨C,?_,?_⟩
  · refine TotallyBounded.isCompact_of_isClosed (Metric.totallyBounded_iff.mpr ?_)
      (isClosed_iInter fun _ => isClosed_cthickening)
    intro δ hδ
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const (half_pos hδ)).exists
    obtain ⟨F,hF,hcover⟩ := Metric.totallyBounded_iff.mp (hK n).totallyBounded _ (half_pos hδ)
    refine ⟨F,hF,fun x hx => ?_⟩
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (half_pos hδ) hn (K n) (mem_iInter.mp hx n))
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcover hy)
    exact mem_iUnion₂.mpr ⟨z,hz,(dist_triangle x y z).trans_lt
      ((add_lt_add hxy (mem_ball.mp hyz)).trans_eq (add_halves δ))⟩
  · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    rw [show Cᶜ = ⋃ n, (cthickening (u n) (K n))ᶜ from compl_iInter _]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n => h n j).trans hs.le)

include hc in
theorem lp_limit : ∃ ν : ProbabilityMeasure Z, Tendsto
    (fun n => levyProkhorovDist (μ n : Measure Z) (ν : Measure Z)) atTop (𝓝 0) := by
  obtain ⟨ν,_,φ,hφ,hh⟩ := (isCompact_closure_of_isTightMeasureSet (S := range μ)
    (lp_tight μ hc)).tendsto_subseq (x := μ) (fun n => subset_closure (mem_range_self n))
  refine ⟨ν,?_⟩
  have hv := tendsto_nhds_of_cauchySeq_of_subseq hc hφ.tendsto_atTop
    ((LevyProkhorov.probabilityMeasureHomeomorph.continuous.tendsto ν).comp hh)
  exact tendsto_iff_dist_tendsto_zero.mp hv

end WP.V5.MeasuredGeometry.Sampling
