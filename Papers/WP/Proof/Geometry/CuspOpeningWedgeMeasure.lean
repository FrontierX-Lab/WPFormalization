import Papers.WP.Proof.Geometry.CuspOpeningTraceAE

/-! Product-measure area and full local Dirichlet integral of the actual
two-seam wedge in (O.6), including its ideal corner. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.CuspOpening

/-- The original wedge in height/horizontal order `(y,x)`. -/
def openingWedgeRegion (d Y : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc 0 Y ∧ p.2 ∈ Icc (-wedgeWidth d p.1) 0}

theorem measurableSet_openingWedgeRegion (d Y : ℝ) : MeasurableSet (openingWedgeRegion d Y) := by
  have hW : Measurable (wedgeWidth d) := by unfold wedgeWidth; fun_prop
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_le (hW.comp measurable_fst).neg measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

/-- Exact Tonelli integration of any height-only density on the literal
curved wedge. -/
theorem openingWedge_integral_of_height (d Y : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in openingWedgeRegion d Y, f p.1) =
      ∫⁻ y in Ioc 0 Y, f y * ENNReal.ofReal (wedgeWidth d y) := by
  classical
  let W := openingWedgeRegion d Y
  let g : ℝ × ℝ → ℝ≥0∞ := W.indicator (fun p => f p.1)
  have hW : MeasurableSet W := measurableSet_openingWedgeRegion d Y
  have hg : Measurable g := (hf.comp measurable_fst).indicator hW
  rw [←lintegral_indicator hW,Measure.volume_eq_prod,lintegral_prod g hg.aemeasurable,
    ←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro y
  rw [indicator_apply]
  by_cases hy : y ∈ Ioc (0:ℝ) Y
  · have he : (fun x : ℝ => g (y,x)) =
        (Icc (-wedgeWidth d y) 0).indicator (fun _ => f y) := by
      funext x
      simp only [g, W, openingWedgeRegion, indicator_apply, mem_ofPred_eq, hy,true_and]
    rw [he,lintegral_indicator measurableSet_Icc, setLIntegral_const,Real.volume_Icc,sub_neg_eq_add,
      zero_add,ite_eq_left hy]
  · have he : (fun x : ℝ => g (y,x)) = fun _ => 0 := by
      funext x
      simp only [g,W,openingWedgeRegion,indicator_apply,mem_ofPred_eq,hy,false_and,ite_false]
    rw [he,lintegral_zero,ite_eq_right hy]

/-- Hyperbolic area on the same two-dimensional wedge, with no truncation
away from its ideal corner. -/
theorem openingWedge_hyperbolic_area_le {d Y : ℝ} (hd : 0 < d)
    (hDY : d*Y ≤ 1/4) :
    (∫⁻ p in openingWedgeRegion d Y, ENNReal.ofReal (1/p.1^2)) ≤
      ENNReal.ofReal (2*d*Y) := by
  rw [openingWedge_integral_of_height d Y (fun y : ℝ => ENNReal.ofReal (1/y^2)) (by fun_prop)]
  calc
    _ ≤ ∫⁻ _ in Ioc 0 Y, ENNReal.ofReal (2*d) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hyD := (mul_le_mul_of_nonneg_left hy.2 hd.le).trans hDY
      rw [←ENNReal.ofReal_mul (by positivity),mul_comm,one_div,←div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (wedgeAreaDensity_bounds hd hy.1.le hyD).2
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,←ENNReal.ofReal_mul (by positivity)]

/-- The literal cross-section estimate in the first inequality of (O.6),
including the full ideal corner and every Lipschitz logarithmic trace. -/
theorem openingWedge_actual_energy_le_section_integral {d Y : ℝ} (hd : 0 < d)
    (hY : 0 ≤ Y) (hDY : d*Y ≤ 1/4) {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    (∫⁻ p in openingWedgeRegion d Y,
      ENNReal.ofReal (wedgeGradientSquared d (logOpeningTrace f) p.2 p.1)) ≤
      ENNReal.ofReal (49 * ∫ y in (0:ℝ)..Y, wedgeEnergyDensity d (M:ℝ) y) := by
  let W := openingWedgeRegion d Y
  let Good (y : ℝ) := DifferentiableAt ℝ (logOpeningTrace f) y ∧
    DifferentiableAt ℝ (logOpeningTrace f) (seamHeight d y)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 Y)
  let Bad := {y : ℝ | ¬ Good y}
  let U := toMeasurable μ Bad
  let N := U ∩ Ioc (0:ℝ) Y
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hN₀ : volume N = 0 := by
    have hBad : μ Bad = 0 := ae_iff.mp (opening_log_traces_differentiable_ae hd hDY hM)
    rw [←Measure.restrict_apply hU,measure_toMeasurable,hBad]
  have hProdNull : (volume : Measure (ℝ×ℝ)) (N ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,hN₀,zero_mul]
  have hOut : ∀ᵐ p ∂(volume : Measure (ℝ×ℝ)).restrict W, p ∉ N ×ˢ (univ : Set ℝ) := by
    apply ae_iff.mpr
    simp only [not_not]
    exact le_antisymm (((Measure.restrict_le_self (s:=W)) _).trans hProdNull.le) bot_le
  let majorant (y : ℝ) := (49:ℝ) * (M:ℝ)^2 * (d^2+1/y^2)
  have hF : Measurable (fun y => ENNReal.ofReal (majorant y)) := by
    dsimp only [majorant]
    fun_prop
  calc
    _ ≤ ∫⁻ p in W, ENNReal.ofReal (majorant p.1) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_openingWedgeRegion d Y), hOut] with p hp hOut'
      have hyD := (mul_le_mul_of_nonneg_left hp.1.2 hd.le).trans hDY
      have hGood : Good p.1 := by
        by_contra hbad
        apply hOut'
        exact ⟨⟨subset_toMeasurable μ Bad hbad,hp.1⟩,mem_univ _⟩
      exact ENNReal.ofReal_le_ofReal (wedgeGradientSquared_bound hd hp.1.1 hyD hp.2
        (logOpeningTrace f) M (logOpeningTrace_lipschitz_in_log hM) hGood.1 hGood.2)
    _ = ∫⁻ y in Ioc 0 Y, ENNReal.ofReal (majorant y) * ENNReal.ofReal (wedgeWidth d y) :=
      openingWedge_integral_of_height d Y _ hF
    _ = ∫⁻ y in Ioc 0 Y, ENNReal.ofReal (49 * wedgeEnergyDensity d (M:ℝ) y) := by
      apply lintegral_congr
      intro y
      rw [←ENNReal.ofReal_mul (by dsimp [majorant]; positivity)]
      congr 1
      dsimp only [majorant,wedgeEnergyDensity]
      ring
    _ = _ := by
      have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hY).mp
        (wedgeEnergyDensity_intervalIntegrable (M:=(M:ℝ)) hd hY hDY)
      have h₀ : 0 ≤ᵐ[volume.restrict (Ioc 0 Y)] (fun y => 49 * wedgeEnergyDensity d (M:ℝ) y) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact mul_nonneg (by norm_num) ((wedgeEnergyDensity_bounds hd hy.1.le
          ((mul_le_mul_of_nonneg_left hy.2 hd.le).trans hDY)).1)
      rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hY]
      exact (ofReal_integral_eq_lintegral_ofReal (hI.const_mul 49) h₀).symm

/-- The scalar section integral retains both terms of the original
estimated integral. The quadratic cross-section term is integrated exactly. -/
theorem openingWedge_section_integral_le_cubic {d M Y : ℝ} (hd : 0 < d)
    (hY : 0 ≤ Y) (hDY : d*Y ≤ 1/4) :
    (∫ y in (0:ℝ)..Y, wedgeEnergyDensity d M y) ≤
      2 * M^2 * (d*Y + d^3*Y^3/3) := by
  have hI := wedgeEnergyDensity_intervalIntegrable (M:=M) hd hY hDY
  have hP : Continuous (fun y : ℝ => (2 * M^2 * d^3) * y^2) := by fun_prop
  calc
    _ ≤ ∫ y in (0:ℝ)..Y, (2*M^2*d) + (2*M^2*d^3)*y^2 := by
      apply intervalIntegral.integral_mono_on hY hI (intervalIntegrable_const.add (hP.intervalIntegrable _ _))
      intro y hy
      have hyD := (mul_le_mul_of_nonneg_left hy.2 hd.le).trans hDY
      have hw := (wedgeWidth_bounds hd hy.1 hyD).2
      have ha := (wedgeAreaDensity_bounds hd hy.1 hyD).2
      have hb := (mul_le_mul_of_nonneg_left
        (add_le_add ha (mul_le_mul_of_nonneg_left hw (sq_nonneg d))) (sq_nonneg M))
      unfold wedgeEnergyDensity
      refine hb.trans_eq ?_
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hP.intervalIntegrable _ _),
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
      norm_num [smul_eq_mul]
      ring

/-- The original sequence of bounds in (O.6): the genuine two-dimensional
integral, its width-weighted one-dimensional majorant, and its quadratic
cross-section contribution before using smallness of the physical strip. -/
theorem openingWedge_actual_energy_chain {d Y : ℝ} (hd : 0 < d)
    (hY : 0 ≤ Y) (hDY : d*Y ≤ 1/4) {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    (∫⁻ p in openingWedgeRegion d Y,
      ENNReal.ofReal (wedgeGradientSquared d (logOpeningTrace f) p.2 p.1)) ≤
      ENNReal.ofReal (49 * ∫ y in (0:ℝ)..Y, wedgeEnergyDensity d (M:ℝ) y) ∧
    (49 * ∫ y in (0:ℝ)..Y, wedgeEnergyDensity d (M:ℝ) y) ≤
      98 * (M:ℝ)^2 * (d*Y + d^3*Y^3) ∧
    98 * (M:ℝ)^2 * (d*Y + d^3*Y^3) ≤ 147*(M:ℝ)^2*d*Y := by
  refine ⟨openingWedge_actual_energy_le_section_integral hd hY hDY hM,?_,?_⟩
  · calc
      _ ≤ 49 * (2 * (M:ℝ)^2 * (d*Y + d^3*Y^3/3)) :=
        mul_le_mul_of_nonneg_left (openingWedge_section_integral_le_cubic hd hY hDY) (by norm_num)
      _ = 98 * (M:ℝ)^2 * (d*Y + d^3*Y^3/3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (by have h := mul_nonneg (pow_nonneg hd.le 3) (pow_nonneg hY 3); linarith))
        (by positivity)
  · have hdY : 0 ≤ d*Y := mul_nonneg hd.le hY
    have hsq := (sq_le_sq₀ hdY (by norm_num : (0:ℝ) ≤ 1/4)).mpr hDY
    have hc : d^3*Y^3 ≤ d*Y/2 := by
      calc
        _ = (d*Y)*(d*Y)^2 := by ring
        _ ≤ (d*Y)*(1/4:ℝ)^2 := mul_le_mul_of_nonneg_left hsq hdY
        _ ≤ _ := by linarith
    calc
      _ ≤ 98*(M:ℝ)^2*(d*Y+d*Y/2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (by positivity)
      _ = _ := by ring

/-- The fully integrated energy bound at the original small-wedge scale. -/
theorem openingWedge_actual_energy_le {d Y : ℝ} (hd : 0 < d)
    (hDY : d*Y ≤ 1/4) {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    (∫⁻ p in openingWedgeRegion d Y,
      ENNReal.ofReal (wedgeGradientSquared d (logOpeningTrace f) p.2 p.1)) ≤
      ENNReal.ofReal (147*(M:ℝ)^2*d*Y) := by
  by_cases hY : 0 ≤ Y
  · obtain ⟨h,h₁,h₂⟩ := openingWedge_actual_energy_chain hd hY hDY hM
    exact h.trans (ENNReal.ofReal_le_ofReal (h₁.trans h₂))
  · have he : openingWedgeRegion d Y = ∅ := by
      ext p
      simp only [openingWedgeRegion,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun h => hY (h.1.1.le.trans h.1.2)
    rw [he,setLIntegral_empty]
    exact bot_le

end WP.V5.CuspOpening
