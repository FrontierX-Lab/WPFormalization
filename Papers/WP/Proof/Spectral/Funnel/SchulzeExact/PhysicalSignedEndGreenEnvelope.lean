import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndKernelL2Envelope
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The inward and outward parts of the original signed model are
measured in the fixed physical Lebesgue area cell. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- The actual signed model uses the same square-integrable near-waist
majorant on both sides. The single radial axis carries no area. -/
theorem physical_signed_end_kernel_envelope_memLp (r : ℝ) (hr : 1 / 2 < r) :
    MemLp (fun b : ℝ => physicalEndKernelEnvelope r |b|) 2 volume := by
  have hMeas : Measurable (physicalEndKernelEnvelope r) := by
    exact Measurable.ite measurableSet_Iic (measurable_id.pow_const (r-1)) (measurable_id.pow_const (-r))
  have hAbs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  apply (memLp_two_iff_integrable_sq (hMeas.comp hAbs).aestronglyMeasurable).mpr
  let g (x : ℝ) := (physicalEndKernelEnvelope r x)^2
  let f (x : ℝ) := g |x|
  have hG : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mp
      (physical_end_kernel_envelope_memLp r hr)
  have hPos : IntegrableOn f (Ioi 0) volume := hG.congr_fun
    (fun x hx => by change g x = g |x|; rw [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
  have hNeg : IntegrableOn f (Iio 0) volume := by
    have h := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hG
    have hI : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    rw [hI] at h
    have hEq : EqOn (g ∘ fun x : ℝ => -x) f (Iio (0 : ℝ)) := by
      intro x hx
      change g (-x) = g |x|
      rw [abs_of_neg (show x < 0 from hx)]
    exact h.congr_fun hEq measurableSet_Iio
  have hPos' : IntegrableOn f (Ici 0) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (0 : ℝ)))]
    exact hPos
  have hAll : IntegrableOn f univ volume := by
    rw [← union_compl_self (Iio (0 : ℝ)),compl_Iio]
    exact hNeg.union hPos'
  simpa only [f,g,Function.comp_def,IntegrableOn,Measure.restrict_univ] using hAll

/-- Away from zero the complete signed model has the ordinary decay
majorant `(1+|b|)^(-r)` in its exact physical area coordinate. -/
theorem positive_signed_end_kernel_envelope_memLp (r : ℝ) (hr : 1 / 2 < r) :
    MemLp (fun b : ℝ => (1+|b|)^(-r)) 2 volume := by
  have hM : Measurable (fun b : ℝ => (1+|b|)^(-r)) :=
    (measurable_const.add continuous_abs.measurable).pow_const _
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
  have h := integrable_one_add_norm (E := ℝ) (r := 2*r) (μ := (volume : Measure ℝ))
    (by simpa using (show (1 : ℝ) < 2*r by linarith))
  refine h.congr ?_
  exact Eventually.of_forall fun x => by
    have he : -r * ((2 : ℕ) : ℝ) = -(2*r) := by push_cast; ring
    change (1+‖x‖)^(-(2*r)) = ((1+|x|)^(-r))^2
    rw [Real.norm_eq_abs,← Real.rpow_natCast,← Real.rpow_mul (by positivity),he]

end WP.V5.Spectral.SchulzeExact
