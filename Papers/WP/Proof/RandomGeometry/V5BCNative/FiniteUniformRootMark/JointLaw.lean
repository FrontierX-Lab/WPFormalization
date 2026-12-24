import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.Kernel

/-! Actual varying-shape marked finite-code law with its exact original
finite-tree marginal. The sampling law is not a free interface field. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteUniformRootMark
open Common Common.Followup MeasureTheory Set

/-- All raw sizes, including zero, without supplying a fake probability at
zero. The uniform vertex/corner/point extension forgets to the SAME law. -/
theorem markedCodeLaw_forget (θ : ℝ) (N : ℕ) :
    (markedCodeLaw θ N).map forgetMark=fixedSizeTreeMeasure θ N := by
  have hd : Measurable (fun q : MarkedCode => Measure.dirac (forgetMark q)) :=
    Measure.measurable_dirac.comp measurable_forgetMark
  rw [←Measure.bind_dirac_eq_map _ measurable_forgetMark,markedCodeLaw,
    Measure.bind_bind measurable_attachMark.aemeasurable hd.aemeasurable]
  simp_rw [Measure.bind_dirac_eq_map _ measurable_forgetMark,attachMark_forget]
  exact Measure.bind_dirac

/-- Probability on literal shape/angle/index/corner/area-point data, for
fixed theta including0 and positive native nonroot size N. -/
theorem markedCodeLaw_probability (θ : SpineType) (N : ℕ) (hN : 0<N) :
    IsProbabilityMeasure (markedCodeLaw θ.val N) := by
  let := fixedSize_probability θ N hN
  let : IsProbabilityMeasure ((markedCodeLaw θ.val N).map forgetMark) := by
    rw [markedCodeLaw_forget]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_forgetMark.aemeasurable

end WP.V5.Brownian.BC.FiniteUniformRootMark
