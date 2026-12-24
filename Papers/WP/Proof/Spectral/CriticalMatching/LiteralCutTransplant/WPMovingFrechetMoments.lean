import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFrechetLaw
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact reciprocal exponential law and fractional limit moment in
(16.8), on the previously constructed Fréchet measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory ProbabilityTheory Real Filter
open WP.V5.Task2.CriticalMoving
open scoped ENNReal _root_.Topology

/-- The constructed Fréchet law is exactly `κ₀/E` for the canonical
rate-one exponential law. -/
theorem movingEdgeFrechetLaw_reciprocal_exponential :
    (movingEdgeFrechetLaw : Measure ℝ) =
      Measure.map (fun t : ℝ => edgeIntensityConstant/t) (expMeasure 1) := by
  let μ := expMeasure 1
  let f (t : ℝ) := edgeIntensityConstant/t
  let : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (by norm_num)
  have hκ : 0 < edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  have hf : Measurable f := measurable_const.div measurable_id
  let : IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hCDF (t : ℝ) : μ.real (Iic t) = if 0 ≤ t then 1-exp (-t) else 0 := by
    rw [← cdf_eq_real]
    simpa only [μ,one_mul] using cdf_expMeasure_eq (by norm_num : (0:ℝ)<1) t
  have hNull (t : ℝ) : μ {t} = 0 := by
    change (volume.withDensity (gammaPDF 1 1)) {t} = 0
    exact (withDensity_absolutelyContinuous volume _) (measure_singleton t)
  have hPos : ∀ᵐ t : ℝ ∂μ, 0 < t := by
    apply ae_iff.mpr
    rw [show {t : ℝ | ¬0 < t} = Iic 0 by ext t; simp only [mem_ofPred_eq,not_lt,mem_Iic]]
    have he : (μ (Iic 0)).toReal = 0 := by simpa [measureReal_def] using hCDF 0
    exact ((ENNReal.toReal_eq_zero_iff _).1 he).resolve_right (measure_ne_top μ _)
  apply Measure.ext_of_Iic
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (movingEdgeFrechetLaw : Measure ℝ).real (Iic x) = (μ.map f (Iic x)).toReal
  rw [movingEdgeFrechetLaw_cdf,Measure.map_apply hf measurableSet_Iic]
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have he : f ⁻¹' Iic x =ᵐ[μ] Ici (edgeIntensityConstant/x) := by
      filter_upwards [hPos] with t ht
      apply propext
      change edgeIntensityConstant/t ≤ x ↔ edgeIntensityConstant/x ≤ t
      rw [div_le_iff₀ ht,div_le_iff₀ hx,mul_comm x t]
    rw [measure_congr he]
    let r := edgeIntensityConstant/x
    have hr : 0 ≤ r := div_nonneg hκ.le hx.le
    change exp (-edgeIntensityConstant/x) = μ.real (Ici r)
    have hIio : μ.real (Iio r) = μ.real (Iic r) := by
      rw [← Iic_sdiff_right,measureReal_sdiff_null]
      rw [measureReal_def,hNull,ENNReal.toReal_zero]
    rw [← compl_Iio,measureReal_compl measurableSet_Iio,hIio,hCDF,ite_eq_left hr,measureReal_def,measure_univ,ENNReal.toReal_one]
    rw [sub_sub_cancel]
    simp only [r,neg_div]
  · rw [ite_eq_right hx]
    have he : f ⁻¹' Iic x =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [hPos] with t ht
      apply propext
      change edgeIntensityConstant/t ≤ x ↔ False
      exact iff_false_intro (not_le_of_gt ((le_of_not_gt hx).trans_lt (div_pos hκ ht)))
    rw [measure_congr he,measure_empty,ENNReal.toReal_zero]

/-- Integrability and exact `κ₀^p Γ(1-p)` moment of the Fréchet limit. -/
theorem movingEdgeFrechetLaw_fractional_moment (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Integrable (fun x : ℝ => x^p) (movingEdgeFrechetLaw : Measure ℝ) ∧
    (∫ x : ℝ,x^p ∂(movingEdgeFrechetLaw : Measure ℝ)) = edgeIntensityConstant^p*Gamma (1-p) := by
  let μ := expMeasure 1
  let f (t : ℝ) := edgeIntensityConstant/t
  let w (t : ℝ) := exponentialPDF 1 t
  let F (t : ℝ) := (w t).toReal*(f t)^p
  have hκ : 0 < edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  have hf : Measurable f := measurable_const.div measurable_id
  have hPow : Measurable (fun x : ℝ => x^p) := measurable_id.pow_const p
  have hw : Measurable w := by dsimp only [w,exponentialPDF]; fun_prop
  have hwFin : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), w t < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hR (t : ℝ) (ht : 0 < t) : F t = edgeIntensityConstant^p*(exp (-t)*t^((1-p)-1)) := by
    dsimp only [F,w,f]
    rw [exponentialPDF_of_nonneg ht.le]
    simp only [one_mul,ENNReal.toReal_ofReal (exp_nonneg _)]
    rw [div_rpow hκ.le ht.le,show 1-p-1 = -p by ring,rpow_neg ht.le]
    ring
  have hI : IntegrableOn F (Ioi (0:ℝ)) := by
    have hi : IntegrableOn (fun t : ℝ => edgeIntensityConstant^p*(exp (-t)*t^((1-p)-1))) (Ioi 0) :=
      (Real.GammaIntegral_convergent (sub_pos.mpr hp1)).const_mul _
    exact hi.congr_fun (fun t ht => (hR t ht).symm) measurableSet_Ioi
  have hZero (t : ℝ) (ht : ¬0 < t) : F t = 0 := by
    rcases lt_or_eq_of_le (le_of_not_gt ht) with ht|rfl
    · simp only [F,w,exponentialPDF_of_neg ht,ENNReal.toReal_zero,zero_mul]
    · simp only [F,f,div_zero,zero_rpow hp.ne',mul_zero]
  have hV : Integrable F volume := by
    rw [← integrableOn_univ]
    exact hI.of_forall_sdiff_eq_zero MeasurableSet.univ (fun t ht => hZero t ht.2)
  have hμ : μ = (volume : Measure ℝ).withDensity w := rfl
  have hInt : Integrable (fun t => (f t)^p) μ := by
    rw [hμ,integrable_withDensity_iff_integrable_smul' hw hwFin]
    simpa only [smul_eq_mul] using hV
  rw [movingEdgeFrechetLaw_reciprocal_exponential]
  refine ⟨(integrable_map_measure hPow.aestronglyMeasurable hf.aemeasurable).mpr hInt,?_⟩
  rw [integral_map hf.aemeasurable hPow.aestronglyMeasurable]
  change (∫ t,(f t)^p ∂μ) = _
  rw [hμ,integral_withDensity_eq_integral_toReal_smul hw hwFin]
  change (∫ t,F t) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hZero t ht)]
  calc
    _ = ∫ t in Ioi (0:ℝ),edgeIntensityConstant^p*(exp (-t)*t^((1-p)-1)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => hR t ht)
    _ = _ := by rw [integral_const_mul,← Real.Gamma_eq_integral (sub_pos.mpr hp1)]

end WP.V5.Stage1.LiteralCutTransplant
