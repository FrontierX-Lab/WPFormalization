import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Measurability and left equivariance of density along right translates. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

variable {G : Type*} [Group G] {u : ℝ → G} {F : Set G}

/-- Missing length along a right shear, divided by the radius. -/
def flowGap (u : ℝ → G) (F : Set G) (x : G) (r : ℝ) : ℝ :=
  volume.real {t : ℝ | |t| ≤ r ∧ x * u t ∉ F} / r

/-- Full one-dimensional density along the shear at the initial point. -/
def FlowDense (u : ℝ → G) (F : Set G) (x : G) : Prop :=
  Tendsto (flowGap u F x) (𝓝[>] 0) (𝓝 0)

theorem flowDense_mul_iff (γ : G) (hF : ∀ y : G, γ * y ∈ F ↔ y ∈ F) (x : G) :
    FlowDense u F (γ * x) ↔ FlowDense u F x := by
  have h : flowGap u F (γ * x) = flowGap u F x := by
    funext r
    simp only [flowGap, mul_assoc, hF]
  rw [FlowDense, FlowDense, h]

private theorem flowDense_rat_iff (x : G) :
    FlowDense u F x ↔ Tendsto (fun q : ℚ => flowGap u F x q)
      (comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)) (𝓝 0) := by
  refine ⟨fun h => Tendsto.comp h tendsto_comap, fun h => ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_comap.mp (Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε)))
  filter_upwards [Ioc_mem_nhdsGT (show 0 < δ / 2 from half_pos hδ)] with r hr
  have hr' : 0 < r := hr.1
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show r < 2 * r by linarith)
  have hq₀ : 0 < (q : ℝ) := hr'.trans hq
  have hq₁ := hd (show (q : ℝ) ∈ Ioc 0 δ from ⟨hq₀, by linarith [hr.2]⟩) q rfl
  rw [Real.dist_eq, sub_zero, abs_lt] at hq₁ ⊢
  have hh := (div_lt_iff₀ hq₀).mp hq₁.2
  constructor
  · exact (neg_neg_of_pos hε).trans_le (div_nonneg measureReal_nonneg hr'.le)
  refine (div_lt_iff₀ hr').mpr ?_
  have hμ : volume {t : ℝ | |t| ≤ (q : ℝ) ∧ x * u t ∉ F} ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (show volume (closedBall (0 : ℝ) (q : ℝ)) < ⊤ from measure_closedBall_lt_top).ne
      (measure_mono ?_)
    exact fun t ht => by simpa only [mem_closedBall, Real.dist_eq, sub_zero] using ht.1
  refine lt_of_le_of_lt (measureReal_mono (s₁ := {t : ℝ | |t| ≤ r ∧ x * u t ∉ F})
    (s₂ := {t : ℝ | |t| ≤ (q : ℝ) ∧ x * u t ∉ F}) (fun t ht => ⟨ht.1.trans hq.le, ht.2⟩) hμ) ?_
  exact hh.trans (by nlinarith)

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G]

theorem measurable_flowGap (hu : Continuous u) (hF : MeasurableSet F) (r : ℝ) :
    Measurable (fun x : G => flowGap u F x r) := by
  have hm : MeasurableSet {p : G × ℝ | |p.2| ≤ r ∧ p.1 * u p.2 ∉ F} :=
    (measurableSet_le continuous_snd.abs.measurable measurable_const).inter
      (hF.compl.preimage (measurable_fst.mul (hu.measurable.comp measurable_snd)))
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal.div_const r

theorem measurableSet_flowDense (hu : Continuous u) (hF : MeasurableSet F) :
    MeasurableSet {x | FlowDense u F x} := by
  simp_rw [flowDense_rat_iff]
  exact measurableSet_tendsto _ (fun q : ℚ => measurable_flowGap hu hF q)

end WP.V5.Local.ConformalWitness.Hopf
