import Papers.WP.Proof.Local.MarkedDegreeLarge

/-! The maximum degree is small on the conditioned tree, even after summing over ranks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def degreeOverflow (J N : ℕ) := ordinaryMarkedWordReadout ⁻¹'
  costExceeded (J * N) (ENNReal.ofReal ((N : ℝ) ^ 8))

theorem degreeOverflow_tail (J : ℕ) {N : ℕ} (hn : 0 < N) :
    criticalTreeMeasure (Real.pi / 2) (degreeOverflow J N) ≤
      ENNReal.ofReal (J * costMean.toReal / (N : ℝ)^7) := by
  have ht := degreeCost_tail (J * N) (ENNReal.ofReal ((N:ℝ)^8))
  rw [originalOrdinaryMarkedWordLaw,Measure.map_apply measurable_ordinaryMarkedWordReadout
    (Set.to_countable _).measurableSet,mul_comm] at ht
  have hp : 0 < ENNReal.ofReal ((N:ℝ)^8) := ENNReal.ofReal_pos.mpr (by positivity)
  refine ((ENNReal.le_div_iff_mul_le (Or.inl hp.ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ht).trans ?_
  rw [← ENNReal.ofReal_toReal costMean_finite,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact le_of_eq (by field_simp)

theorem degreeOverflow_vanishes (J : ℕ) :
    Tendsto (fun N => (ChildLaw.conditionedChild N).real (degreeOverflow J N)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hC⟩ := originalHalfType_fixedSize_event_bound
  have hl : Tendsto (fun N : ℕ => (J * costMean.toReal / c) / (N:ℝ)^5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 5 ≠ 0) |>.comp
      tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,hC] with N hn hh
  rw [ChildLaw.conditionedChild_eq_fixedSize _ hn]
  apply (hh _ _ ENNReal.ofReal_ne_top (degreeOverflow_tail J hn)).trans
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
