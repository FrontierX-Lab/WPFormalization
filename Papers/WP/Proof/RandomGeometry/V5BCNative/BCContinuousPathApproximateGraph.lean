import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Approximating the values and times on the path graph gives uniform
approximation in probability when the reference path laws are tight. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC

variable {T E : Type*} [MetricSpace T] [CompactSpace T] [MetricSpace E]

/-- A fixed compact family of continuous reference paths admits a
common error bound for graph comparisons at nearby times. -/
theorem continuousPath_dist_le_of_approximate_graph
    (K : Set C(T, E)) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : C(T, E)), x ∈ K →
      (∀ s, ∃ t, dist s t < δ ∧ dist (y s) (x t) ≤ η) → dist y x ≤ 2 * η := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ev (a : K × T) := (a.1 : C(T, E)) a.2
  have hEv : Continuous ev := by
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hU := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hEv)
  obtain ⟨δ, hδ, hMod⟩ := hU η hη
  refine ⟨δ, hδ, fun x y hx hGraph => (ContinuousMap.dist_le (by positivity)).2 ?_⟩
  intro s
  obtain ⟨t, hTime, hY⟩ := hGraph s
  have hPoint := hMod (a := (⟨x, hx⟩, t)) (b := (⟨x, hx⟩, s)) (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact hTime)
  exact (dist_triangle (y s) (x t) (x s)).trans (by
    change dist (x t) (x s) < η at hPoint
    linarith only [hY, hPoint])

/-- On the original sequence of sample spaces, vanishing graph errors
and tightness of the reference paths give vanishing uniform errors. -/
theorem continuousPath_dist_in_probability_of_approximate_graph
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n))
    (x y : ∀ n, Ω n → C(T, E)) (hx : ∀ n, Measurable (x n))
    (hTight : IsTightMeasureSet (range fun n => ((μ n).map (x n) : Measure C(T, E))))
    (hGraph : ∀ δ : ℝ, 0 < δ → ∀ a : ℝ, 0 < a →
      Tendsto (fun n => (μ n : Measure (Ω n)).real {ω |
        ¬ ∀ s, ∃ t, dist s t < δ ∧ dist (y n ω s) (x n ω t) ≤ a}) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (μ n : Measure (Ω n)).real {ω | η ≤ dist (y n ω) (x n ω)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / 2
  have he : 0 < e := half_pos hε
  obtain ⟨K, hK, hMass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal e) (ENNReal.ofReal_pos.mpr he)
  let a := η / 3
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨δ, hδ, hMod⟩ := continuousPath_dist_le_of_approximate_graph K hK a ha
  have hLimit := (hGraph δ hδ a ha).eventually_lt_const he
  filter_upwards [hLimit] with n hn
  let bad := {ω : Ω n | ¬ ∀ s, ∃ t, dist s t < δ ∧ dist (y n ω s) (x n ω t) ≤ a}
  let outside := (x n) ⁻¹' Kᶜ
  have hSubset : {ω : Ω n | η ≤ dist (y n ω) (x n ω)} ⊆ bad ∪ outside := by
    intro ω hω
    by_contra hNo
    have hRef : x n ω ∈ K := Classical.byContradiction fun h => hNo (Or.inr h)
    have hLocal : ∀ s, ∃ t, dist s t < δ ∧ dist (y n ω s) (x n ω t) ≤ a :=
      Classical.byContradiction fun h => hNo (Or.inl h)
    have hU := hMod (x n ω) (y n ω) hRef hLocal
    dsimp [a] at hU
    change η ≤ dist (y n ω) (x n ω) at hω
    linarith only [hU, hω, hη]
  have hOut : (μ n : Measure (Ω n)).real outside ≤ e := by
    have hKMass := hMass ((μ n).map (x n) : Measure C(T, E)) (mem_range_self n)
    rw [(μ n).map_apply' (hx n).aemeasurable hK.isClosed.measurableSet.compl] at hKMass
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hKMass |>.trans_eq
      (ENNReal.toReal_ofReal he.le)
  have hFew := measureReal_mono (μ := (μ n : Measure (Ω n))) hSubset
  have hUnion := measureReal_union_le (μ := (μ n : Measure (Ω n))) bad outside
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change (μ n : Measure (Ω n)).real bad < e at hn
  calc
    _ ≤ (μ n : Measure (Ω n)).real (bad ∪ outside) := hFew
    _ ≤ (μ n : Measure (Ω n)).real bad + (μ n : Measure (Ω n)).real outside := hUnion
    _ < ε := by dsimp [e] at hn hOut; linarith only [hn, hOut]

end WP.V5.Brownian.BC
