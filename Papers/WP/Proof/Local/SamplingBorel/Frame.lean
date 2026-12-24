import Papers.WP.Proof.Local.SamplingBorel.CountingOne

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.SamplingBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple
open WP.V5.Local.Factorial

/-- The pointwise frame Borel field of PrimitiveSamplingMeasurability is a
PROVED property of the fixed actual configuration, for every group/radius.
This does not assert the separate parametric surface-law family field. -/
theorem measurable_frameConfiguration (Gamma : SurfaceGroup) (R : ℝ) :
    Measurable (frameConfiguration Gamma R) := by
  apply measurable_comap_iff.mpr
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : (fun fr=>(frameConfiguration Gamma R fr).countingMeasure s)=
      quotientTupleSum Gamma R 1 univ (allTupleSubset_invariant Gamma 1)
        (fun a=>if a 0∈s then 1 else 0) :=
    funext (counting_frame_eval_eq_tupleOne Gamma R s hs)
  change Measurable (fun fr=>(frameConfiguration Gamma R fr).countingMeasure s)
  rw [he]
  apply measurable_quotientTupleSum
  convert (measurable_const.indicator (hs.preimage (measurable_pi_apply 0)) :
    Measurable (((fun a : Fin 1 → PSL2 => a 0) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)))) using 1
  funext a
  by_cases h : a 0 ∈ s <;> simp [Set.indicator, h]

end WP.V5.Local.SamplingBorel
