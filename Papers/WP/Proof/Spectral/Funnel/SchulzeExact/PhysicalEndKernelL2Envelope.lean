import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The true separated kernels and their first normal derivatives have one
square-integrable envelope on each physical half-cylinder. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- Near the waist the physical envelope is `a ^ (s-1)`. Far along the
complete elementary model it is `a ^ (-s)`. -/
def physicalEndKernelEnvelope (s a : ℝ) : ℝ :=
  if a ≤ 1 then a ^ (s - 1) else a ^ (-s)

/-- The two true Green decay exponents meet precisely in `L²` whenever
`s > 1/2`. This uses the actual area-coordinate Lebesgue measure. -/
theorem physical_end_kernel_envelope_memLp (s : ℝ) (hs : 1 / 2 < s) :
    MemLp (physicalEndKernelEnvelope s) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hM : Measurable (physicalEndKernelEnvelope s) :=
    Measurable.ite (measurableSet_Iic (a := (1 : ℝ)))
      (measurable_id.pow_const (s - 1)) (measurable_id.pow_const (-s))
  rw [memLp_two_iff_integrable_sq hM.aestronglyMeasurable]
  have hNear : IntegrableOn (fun a : ℝ => a ^ (2 * (s - 1))) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume)).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (zero_lt_one : 0 < (1 : ℝ))).mpr (by linarith))
  have hFar : IntegrableOn (fun a : ℝ => a ^ (2 * (-s))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hN : IntegrableOn (fun a => (physicalEndKernelEnvelope s a)^2) (Ioc 0 1) := by
    refine hNear.congr_fun (fun a ha => ?_) measurableSet_Ioc
    rw [physicalEndKernelEnvelope,ite_eq_left ha.2,← Real.rpow_natCast,
      ← Real.rpow_mul ha.1.le]
    congr 1 <;> push_cast <;> ring
  have hF : IntegrableOn (fun a => (physicalEndKernelEnvelope s a)^2) (Ioi 1) := by
    refine hFar.congr_fun (fun a ha => ?_) measurableSet_Ioi
    have ha₀ : 0 ≤ a := zero_le_one.trans ha.le
    rw [physicalEndKernelEnvelope,ite_eq_right (not_le.mpr ha),← Real.rpow_natCast,
      ← Real.rpow_mul ha₀]
    congr 1 <;> push_cast <;> ring
  have hUnion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext a
    constructor
    · rintro (ha | ha)
      · exact ha.1
      · exact zero_lt_one.trans (mem_Ioi.mp ha)
    · intro ha
      exact (le_or_gt a 1).elim (fun ha' => Or.inl ⟨ha,ha'⟩) Or.inr
  rw [← hUnion]
  exact hN.union hF

/-- The same radial envelope is square-integrable on a physical model
with finite angular period, including either half of a pinching cylinder. -/
theorem physical_end_kernel_periodic_envelope_memLp {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [IsFiniteMeasure ν] (s : ℝ) (hs : 1 / 2 < s) :
    MemLp (fun p : ℝ × Θ => physicalEndKernelEnvelope s p.1) 2
      ((volume.restrict (Ioi (0 : ℝ))).prod ν) :=
  (physical_end_kernel_envelope_memLp s hs).comp_fst ν

end WP.V5.Spectral.SchulzeExact
