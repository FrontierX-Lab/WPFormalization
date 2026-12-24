import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.AbelAngleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact absolute Abel norm estimate in Huang (5.42). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory
open scoped ENNReal

/-- The positive-cosh weighted kernel on one literal row of the Abel transform. -/
private def abelWeight (r u : ℝ) : ℝ :=
  Real.cosh (r/2) / √(Real.cosh u-Real.cosh r)

private theorem abel_weight_nonneg (r u : ℝ) : 0 ≤ abelWeight r u :=
  div_nonneg (Real.cosh_pos _).le (Real.sqrt_nonneg _)

private theorem measurable_abel_weight : Measurable (Function.uncurry abelWeight) := by
  have h : Continuous (fun w : ℝ × ℝ => Real.cosh (w.1/2)) := by fun_prop
  have h' : Continuous (fun w : ℝ × ℝ => √(Real.cosh w.2-Real.cosh w.1)) := by fun_prop
  exact h.measurable.div h'.measurable

private theorem norm_lintegral_toReal {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    (∫⁻ x, ‖f x‖ₑ ∂μ).toReal = ∫ x, |f x| ∂μ := by
  simp_rw [← ofReal_norm, Real.norm_eq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ => abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]

set_option maxHeartbeats 3000000 in
-- The Abel norm estimate combines product integration with the singular row integral.
/-- Absolute Abel norm on the positive half-line with the printed normalization.
For a compactly supported even test, the input is its derivative on that half-line. -/
theorem abel_weighted_absolute_integral (d : ℝ → ℝ) (hd : Measurable d)
    (hi : IntegrableOn d (Ioi 0) volume) :
    let K (r : ℝ) := -(1/(√2*Real.pi)) *
      (∫ u in Ioi r, d u / √(Real.cosh u-Real.cosh r)) * Real.cosh (r/2)
    IntegrableOn K (Ioi 0) volume ∧
      2*(∫ r in Ioi 0, |K r|) ≤ ∫ u in Ioi 0, |d u| := by
  intro K
  let μ := volume.restrict (Ioi (0:ℝ))
  let c : ℝ := 1/(√2*Real.pi)
  let F (r u : ℝ) := (Ioi r).indicator (fun u => d u * abelWeight r u) u
  let A (r : ℝ) := -c * ∫ u, F r u ∂μ
  have hc : 0 < c := by unfold c; positivity
  have hF : Measurable (Function.uncurry F) := by
    let G (p : ℝ × ℝ) := d p.2 * abelWeight p.1 p.2
    have hG : Measurable G := (hd.comp measurable_snd).mul measurable_abel_weight
    have hg : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have hEq : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator G := by
      funext p
      rcases p with ⟨r,u⟩
      by_cases hp : r<u <;> simp [F,G,indicator, hp]
    rw [hEq]
    exact hG.indicator hg
  have hA : Measurable A := by
    unfold A
    exact (hF.stronglyMeasurable.integral_prod_right (ν := μ)).measurable.const_mul _
  have hRow (r : ℝ) (hr : 0 < r) : A r = K r := by
    have hS : Ioi r ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hr.le
    have hSet : μ.restrict (Ioi r) = volume.restrict (Ioi r) := by
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ioi]
      congr 1
      exact inter_eq_left.mpr hS
    unfold A F
    rw [integral_indicator measurableSet_Ioi, hSet]
    have hSwap (u : ℝ) : d u * abelWeight r u =
        Real.cosh (r/2) * (d u / √(Real.cosh u-Real.cosh r)) := by
      unfold abelWeight
      ring
    simp_rw [hSwap, integral_const_mul]
    dsimp [c,K]
    ring
  have hInner (u : ℝ) (hu : 0 < u) :
      (∫⁻ r, ‖F r u‖ₑ ∂μ) = ‖d u‖ₑ * ENNReal.ofReal (Real.pi / √2) := by
    have hE (r : ℝ) :
        ‖F r u‖ₑ = (Iio u).indicator (fun r => ‖d u‖ₑ * ENNReal.ofReal (abelWeight r u)) r := by
      unfold F
      by_cases he : r < u
      · rw [indicator_of_mem (show u ∈ Ioi r from he),
          indicator_of_mem (show r ∈ Iio u from he), enorm_mul,
          ← ofReal_norm (abelWeight r u),Real.norm_eq_abs,abs_of_nonneg (abel_weight_nonneg r u)]
      · rw [indicator_of_notMem (show u ∉ Ioi r from he),
          indicator_of_notMem (show r ∉ Iio u from he),enorm_zero]
    simp_rw [hE]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hSet : Iio u ∩ Ioi (0:ℝ) = Ioo 0 u := by
      ext r
      simp [and_comm]
    rw [hSet]
    have hm : Measurable (fun r => abelWeight r u) :=
      measurable_abel_weight.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hm.ennreal_ofReal]
    obtain ⟨hW,hInt⟩ := abel_angle_integral u hu
    have hW' : IntegrableOn (fun r => abelWeight r u) (Ioo 0 u) volume := hW
    rw [← ofReal_integral_eq_lintegral_ofReal hW' (ae_of_all _ fun r => abel_weight_nonneg r u)]
    exact congrArg (fun z : ℝ => ‖d u‖ₑ * ENNReal.ofReal z) hInt
  have hSwap :
      (∫⁻ r, ∫⁻ u, ‖F r u‖ₑ ∂μ ∂μ) =
        (∫⁻ u, ‖d u‖ₑ ∂μ) * ENNReal.ofReal (Real.pi/√2) := by
    rw [lintegral_lintegral_swap (f := fun r u => ‖F r u‖ₑ) hF.enorm.aemeasurable]
    calc
      _ = ∫⁻ u, ‖d u‖ₑ*ENNReal.ofReal (Real.pi/√2) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
        exact hInner u hu
      _ = _ := lintegral_mul_const _ hd.enorm
  have hPoint (r : ℝ) :
      ‖A r‖ₑ ≤ ENNReal.ofReal c * ∫⁻ u, ‖F r u‖ₑ ∂μ := by
    unfold A
    rw [enorm_mul, ← ofReal_norm (-c), Real.norm_eq_abs, abs_neg, abs_of_pos hc]
    gcongr
    exact enorm_integral_le_lintegral_enorm (fun u => F r u)
  have hCoeff : ENNReal.ofReal c * ENNReal.ofReal (Real.pi/√2) = ENNReal.ofReal (1/2) := by
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    have hS : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
    unfold c
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne']
    nlinarith only [hS]
  have hL :
      (∫⁻ r, ‖A r‖ₑ ∂μ) ≤ ENNReal.ofReal (1/2) * ∫⁻ u, ‖d u‖ₑ ∂μ := by
    have hM : Measurable (fun r => ∫⁻ u, ‖F r u‖ₑ ∂μ) :=
      hF.enorm.lintegral_prod_right'
    calc
      _ ≤ ∫⁻ r, ENNReal.ofReal c * ∫⁻ u, ‖F r u‖ₑ ∂μ ∂μ := lintegral_mono hPoint
      _ = ENNReal.ofReal c * ((∫⁻ u, ‖d u‖ₑ ∂μ) * ENNReal.ofReal (Real.pi/√2)) := by
        rw [lintegral_const_mul _ hM,hSwap]
      _ = (ENNReal.ofReal c * ENNReal.ofReal (Real.pi/√2)) *
          (∫⁻ u, ‖d u‖ₑ ∂μ) := by ac_rfl
      _ = _ := by rw [hCoeff]
  have hFinite : ENNReal.ofReal (1/2) * (∫⁻ u, ‖d u‖ₑ ∂μ) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.2
  have hiA : Integrable A μ := ⟨hA.aestronglyMeasurable,hL.trans_lt hFinite⟩
  have hAK : A =ᵐ[μ] K := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    exact hRow r hr
  refine ⟨hiA.congr hAK,?_⟩
  have hn := ENNReal.toReal_mono hFinite.ne hL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2:ℝ)),
    norm_lintegral_toReal hiA, norm_lintegral_toReal hi] at hn
  change 2 * (∫ r, |K r| ∂μ) ≤ ∫ u, |d u| ∂μ
  have hEq : (∫ r, |K r| ∂μ) = ∫ r, |A r| ∂μ :=
    integral_congr_ae (hAK.symm.mono fun _ he => congrArg abs he)
  rw [hEq]
  linarith

end WP.V5.Spectral.ActualTraceDeterministic
