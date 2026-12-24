import Mathlib.Probability.Moments.ComplexMGF

/-! Holomorphic Laplace transform of a real time density with an
exponential absolute moment. The two measures use its genuine signs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped _root_.Topology NNReal ENNReal

private def positiveTimeMeasure : Measure ℝ := (volume:Measure ℝ).restrict (Ioi 0)

private def timeDensitySide (F : ℝ→ℝ) (c : ℝ) : Measure ℝ :=
  positiveTimeMeasure.withDensity (fun t => (Real.toNNReal (c*F t):ℝ≥0∞))

/-- Signed time Laplace transform with its genuine positive/negative
density parts. Its real values below are ordinary Bochner integrals. -/
def positiveTimeSignedLaplace (F : ℝ→ℝ) (z : ℂ) : ℂ :=
  complexMGF (fun t : ℝ=>-t) (timeDensitySide F 1) z -
    complexMGF (fun t : ℝ=>-t) (timeDensitySide F (-1)) z

private theorem timeDensitySide_integrability (F : ℝ→ℝ) (hF : IntegrableOn F (Ioi (0:ℝ)))
    (δ : ℝ) (hExp : IntegrableOn (fun t => exp (δ*t)*|F t|) (Ioi (0:ℝ)))
    (c : ℝ) (hc : |c|≤1) (s : ℝ) (hs : -δ≤s) :
    Integrable (fun t : ℝ=>exp (s*(-t))) (timeDensitySide F c) := by
  have hM : AEMeasurable (fun t=>Real.toNNReal (c*F t)) positiveTimeMeasure :=
    continuous_real_toNNReal.measurable.comp_aemeasurable
      (hF.aestronglyMeasurable.aemeasurable.const_mul c)
  unfold timeDensitySide
  rw [integrable_withDensity_iff_integrable_smul₀ hM]
  have hMeas : Measurable (fun t : ℝ => exp (s*(-t))) := by fun_prop
  refine hExp.mono' (hM.aestronglyMeasurable.smul hMeas.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := ht
  have hCoef : (Real.toNNReal (c*F t):ℝ)≤|F t| := by
    rw [Real.coe_toNNReal']
    apply max_le _ (abs_nonneg _)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc)
  have hDamp : exp (s*(-t))≤exp (δ*t) := by
    apply Real.exp_le_exp.mpr
    simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_right (by linarith : -s≤δ) ht0.le
  rw [NNReal.smul_def,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul hCoef hDamp (Real.exp_pos _).le (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem positive_time_signed_laplace_analyticAt (F : ℝ→ℝ)
    (hF : IntegrableOn F (Ioi (0:ℝ))) (δ : ℝ) (hδ : 0<δ)
    (hExp : IntegrableOn (fun t => exp (δ*t)*|F t|) (Ioi (0:ℝ))) :
    AnalyticAt ℂ (positiveTimeSignedLaplace F) 0 := by
  have hAt (c : ℝ) (hc : |c|≤1) :
      AnalyticAt ℂ (complexMGF (fun t : ℝ => -t) (timeDensitySide F c)) 0 := by
    have hSub : Ioi (-δ) ⊆ integrableExpSet (fun t : ℝ => -t) (timeDensitySide F c) := by
      intro s hs
      exact timeDensitySide_integrability F hF δ hExp c hc s (show -δ<s from hs).le
    have hMem : (0:ℂ).re ∈ interior (integrableExpSet (fun t : ℝ => -t) (timeDensitySide F c)) := by
      apply interior_mono hSub
      rw [isOpen_Ioi.interior_eq,Complex.zero_re]
      exact neg_neg_of_pos hδ
    exact analyticAt_complexMGF hMem
  exact (hAt 1 (by norm_num)).sub (hAt (-1) (by norm_num))

/-- At real nonnegative damping the analytic realization is the literal
signed time integral, including the undamped time integral at zero. -/
theorem positive_time_signed_laplace_ofReal (F : ℝ→ℝ)
    (hF : IntegrableOn F (Ioi (0:ℝ))) (δ : ℝ) (hδ : 0<δ)
    (hExp : IntegrableOn (fun t => exp (δ*t)*|F t|) (Ioi (0:ℝ)))
    (s : ℝ) (hs : 0≤s) :
    positiveTimeSignedLaplace F (s:ℂ) = Complex.ofReal (∫ t in Ioi (0:ℝ), exp (-s*t)*F t) := by
  let μ := positiveTimeMeasure
  let p (c t : ℝ) := Real.toNNReal (c*F t)
  let X (t : ℝ) := exp (s*(-t))
  have hMeas (c : ℝ) : AEMeasurable (p c) μ :=
    continuous_real_toNNReal.measurable.comp_aemeasurable
      (hF.aestronglyMeasurable.aemeasurable.const_mul c)
  have hI (c : ℝ) (hc : |c|≤1) : Integrable (fun t=>p c t • X t) μ :=
    (integrable_withDensity_iff_integrable_smul₀ (hMeas c)).mp
      (timeDensitySide_integrability F hF δ hExp c hc s (by linarith))
  unfold positiveTimeSignedLaplace
  simp only [complexMGF_ofReal,←Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  change ((∫ t, X t ∂timeDensitySide F 1)-(∫ t, X t ∂timeDensitySide F (-1))) = _
  unfold timeDensitySide
  rw [integral_withDensity_eq_integral_smul₀ (hMeas 1),integral_withDensity_eq_integral_smul₀ (hMeas (-1)),
    ←integral_sub (hI 1 (by norm_num)) (hI (-1) (by norm_num))]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  have hDiff : (p 1 t:ℝ)-(p (-1) t:ℝ)=F t := by
    simp only [p,one_mul,neg_one_mul,Real.coe_toNNReal']
    by_cases h : 0≤F t
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_left (by linarith : 0≤-F t),max_eq_right (le_of_not_ge h)]
  change p 1 t • X t-p (-1) t • X t = _
  simp only [NNReal.smul_def,smul_eq_mul,←sub_mul,hDiff]
  unfold X
  rw [mul_neg,neg_mul]
  ring


private theorem log_time_density_integrable (F : ℝ→ℝ) (hF : IntegrableOn F (Ioi (0:ℝ)))
    (δ : ℝ) (hExp : IntegrableOn (fun t => exp (δ*|log t|)*|F t|) (Ioi (0:ℝ)))
    (c : ℝ) (hc : |c|≤1) (z : ℂ) (hz : |z.re|≤δ) :
    Integrable (fun t : ℝ=>Complex.exp (z*(log t:ℂ))) (timeDensitySide F c) := by
  have hM : AEMeasurable (fun t=>Real.toNNReal (c*F t)) positiveTimeMeasure :=
    continuous_real_toNNReal.measurable.comp_aemeasurable
      (hF.aestronglyMeasurable.aemeasurable.const_mul c)
  unfold timeDensitySide
  rw [integrable_withDensity_iff_integrable_smul₀ hM]
  have hMeas : Measurable (fun t : ℝ => Complex.exp (z*(log t:ℂ))) := by fun_prop
  refine hExp.mono' (hM.aestronglyMeasurable.smul hMeas.aestronglyMeasurable) ?_
  apply ae_of_all
  intro t
  have hCoef : (Real.toNNReal (c*F t):ℝ)≤|F t| := by
    rw [Real.coe_toNNReal']
    apply max_le _ (abs_nonneg _)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hc)
  have hE : exp (z.re*log t)≤exp (δ*|log t|) := by
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  change ‖(Real.toNNReal (c*F t)) • Complex.exp (z*(log t:ℂ))‖ ≤ _
  rw [NNReal.smul_def,Complex.real_smul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact (mul_le_mul hCoef hE (Real.exp_pos _).le (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem positive_time_mellin_complex_integrable (F : ℝ→ℝ)
    (hF : IntegrableOn F (Ioi (0:ℝ))) (δ : ℝ)
    (hExp : IntegrableOn (fun t => exp (δ*|log t|)*|F t|) (Ioi (0:ℝ)))
    (z : ℂ) (hz : |z.re|≤δ) :
    IntegrableOn (fun t : ℝ => Complex.exp (z*(log t:ℂ))*(F t:ℂ)) (Ioi (0:ℝ)) := by
  have hM : AEStronglyMeasurable (fun t : ℝ => Complex.exp (z*(log t:ℂ))) positiveTimeMeasure :=
    (by fun_prop : Measurable (fun t : ℝ=>Complex.exp (z*(log t:ℂ)))).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (fun t => (F t:ℂ)) positiveTimeMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hF.aestronglyMeasurable
  refine hExp.mono' (hM.mul hF') ?_
  apply ae_of_all
  intro t
  have hE : exp (z.re*log t)≤exp (δ*|log t|) := by
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  change ‖Complex.exp (z*(log t:ℂ))*(F t:ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right hE (abs_nonneg _)

/-- The literal Mellin integral of the signed time density is holomorphic
on the strip supplied by its absolute exponential logarithmic moment. -/
theorem positive_time_mellin_analyticAt_of_bound (F : ℝ→ℝ)
    (hF : IntegrableOn F (Ioi (0:ℝ))) (δ : ℝ)
    (hExp : IntegrableOn (fun t => exp (δ*|log t|)*|F t|) (Ioi (0:ℝ)))
    (w : ℂ) (hw : |w.re|<δ) :
    AnalyticAt ℂ (fun z => ∫ t in Ioi (0:ℝ), Complex.exp (z*(log t:ℂ))*(F t:ℂ)) w := by
  let μ := positiveTimeMeasure
  let mg (c : ℝ) := complexMGF Real.log (timeDensitySide F c)
  have hAt (c : ℝ) (hc : |c|≤1) : AnalyticAt ℂ (mg c) w := by
    have hSub : Ioo (-δ) δ ⊆ integrableExpSet Real.log (timeDensitySide F c) := by
      intro s hs
      have hs' : |s|≤δ := (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)
      have h := log_time_density_integrable F hF δ hExp c hc (s:ℂ) (by simpa only [Complex.ofReal_re] using hs')
      change Integrable (fun t : ℝ => exp (s*log t)) (timeDensitySide F c)
      simpa only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h.norm
    have hMem : w.re ∈ interior (integrableExpSet Real.log (timeDensitySide F c)) := by
      apply interior_mono hSub
      rw [isOpen_Ioo.interior_eq]
      exact abs_lt.mp hw
    exact analyticAt_complexMGF hMem
  have hEq (z : ℂ) (hz : |z.re|≤δ) : mg 1 z-mg (-1) z=
      ∫ t in Ioi (0:ℝ), Complex.exp (z*(log t:ℂ))*(F t:ℂ) := by
    let p (c t : ℝ) := Real.toNNReal (c*F t)
    let A (t : ℝ) := Complex.exp (z*(log t:ℂ))
    have hM (c : ℝ) : AEMeasurable (p c) μ :=
      continuous_real_toNNReal.measurable.comp_aemeasurable
        (hF.aestronglyMeasurable.aemeasurable.const_mul c)
    have hI (c : ℝ) (hc : |c|≤1) : Integrable (fun t=>p c t • A t) μ :=
      (integrable_withDensity_iff_integrable_smul₀ (hM c)).mp (log_time_density_integrable F hF δ hExp c hc z hz)
    change (∫ t, A t ∂timeDensitySide F 1)-(∫ t, A t ∂timeDensitySide F (-1))=_
    unfold timeDensitySide
    rw [integral_withDensity_eq_integral_smul₀ (hM 1),integral_withDensity_eq_integral_smul₀ (hM (-1)),
      ←integral_sub (hI 1 (by norm_num)) (hI (-1) (by norm_num))]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    have hDiff : (p 1 t:ℝ)-(p (-1) t:ℝ)=F t := by
      simp only [p,one_mul,neg_one_mul,Real.coe_toNNReal']
      by_cases h : 0≤F t
      · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_left (by linarith : 0≤-F t),max_eq_right (le_of_not_ge h)]
    change p 1 t • A t-p (-1) t • A t = A t*(F t:ℂ)
    simp only [NNReal.smul_def,Complex.real_smul]
    rw [←sub_mul,←Complex.ofReal_sub,hDiff,mul_comm]
  apply ((hAt 1 (by norm_num)).sub (hAt (-1) (by norm_num))).congr
  have hn : ∀ᶠ z : ℂ in 𝓝 w, |z.re|<δ :=
    (Complex.continuous_re.abs.continuousAt (x:=w)).tendsto.eventually_lt_const hw
  filter_upwards [hn] with z hz
  exact hEq z hz.le

/-- A positive logarithmic exponential moment supplies analyticity at zero. -/
theorem positive_time_mellin_analyticAt (F : ℝ→ℝ) (hF : IntegrableOn F (Ioi (0:ℝ)))
    (δ : ℝ) (hδ : 0<δ) (hExp : IntegrableOn (fun t => exp (δ*|log t|)*|F t|) (Ioi (0:ℝ))) :
    AnalyticAt ℂ (fun z => ∫ t in Ioi (0:ℝ), Complex.exp (z*(log t:ℂ))*(F t:ℂ)) 0 :=
  positive_time_mellin_analyticAt_of_bound F hF δ hExp 0
    (by simpa only [Complex.zero_re,abs_zero] using hδ)

end WP.V5.Stage1.RegularizedHeat
