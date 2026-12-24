import Papers.WP.Proof.Local.FlowDensityGap
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Almost every point of a measurable set has full density along a continuous shear. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] {u : ℝ → G} {F : Set G}

private theorem ae_flowDense_line (hu : Continuous u)
    (hu' : ∀ s t, u (s + t) = u s * u t) (hF : MeasurableSet F) (x : G) :
    ∀ᵐ s : ℝ ∂volume, x * u s ∈ F → FlowDense u F (x * u s) := by
  let E := {s : ℝ | x * u s ∉ F}
  have hm : MeasurableSet E := hF.compl.preimage (measurable_const.mul hu.measurable)
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm]
    with s hs hx
  have hxs : s ∉ E := fun he => he hx
  rw [Set.indicator_of_notMem hxs] at hs
  have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs).const_mul 2
  rw [ENNReal.toReal_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have he : {t : ℝ | |t| ≤ r ∧ x * u s * u t ∉ F} =
      (fun t => s + t) ⁻¹' (E ∩ closedBall s r) := by
    ext t
    simp only [mem_preimage, mem_inter_iff, E, mem_ofPred_eq, mem_closedBall, Real.dist_eq,
      add_sub_cancel_left, hu', mul_assoc, and_comm]
  simp only [Function.comp_apply, flowGap, he, measureReal_def, measure_preimage_add,
    ENNReal.toReal_div]
  rw [show (volume (closedBall s r)).toReal = 2 * r from Real.volume_real_closedBall hr'.le]
  field_simp

/-- A right-invariant measure suffices. The assertion holds for all positive
    radii tending to zero, independently of any chosen sequence of scales. -/
theorem ae_flowDense (μ : Measure G) [SigmaFinite μ] [μ.IsMulRightInvariant]
    (hu : Continuous u) (hu' : ∀ s t, u (s + t) = u s * u t) (hF : MeasurableSet F) :
    ∀ᵐ x ∂μ, x ∈ F → FlowDense u F x := by
  have hm : MeasurableSet {p : G × ℝ | p.1 * u p.2 ∈ F → FlowDense u F (p.1 * u p.2)} := by
    have he : Measurable (fun p : G × ℝ => p.1 * u p.2) :=
      measurable_fst.mul (hu.measurable.comp measurable_snd)
    simp only [imp_iff_not_or]
    exact (hF.compl.preimage he).union ((measurableSet_flowDense hu hF).preimage he)
  have ha : ∀ᵐ s : ℝ ∂volume, ∀ᵐ x ∂μ, x * u s ∈ F → FlowDense u F (x * u s) :=
    (Measure.ae_ae_comm hm).mp (Eventually.of_forall (ae_flowDense_line hu hu' hF))
  obtain ⟨s, hs⟩ := ha.exists
  exact (eventually_mul_right_iff μ (u s)).mp hs

end WP.V5.Local.ConformalWitness.Hopf
