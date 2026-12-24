import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The exact radial-square law of the two independent lateral
Gaussian coordinates in the three-dimensional radial transition. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace WP.Probability.Wiener

private theorem radial_primitive (T : ℝ≥0) (hT : 0 < T) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ r in Ioi a, ENNReal.ofReal (r/(T:ℝ) * Real.exp (-r^2/(2*(T:ℝ))))) =
      ENNReal.ofReal (Real.exp (-a^2/(2*(T:ℝ)))) := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  let k : ℝ := (2*(T:ℝ))⁻¹
  let g (r : ℝ) : ℝ := -Real.exp (-k*r^2)
  let f (r : ℝ) : ℝ := r/(T:ℝ) * Real.exp (-k*r^2)
  have hd (r : ℝ) : HasDerivAt g (f r) r := by
    convert (((hasDerivAt_pow 2 r).const_mul (-k)).exp).neg using 1
    dsimp [f, k]
    field_simp [hT'.ne']
  have hk : 0 < k := by unfold k; positivity
  have hl : Tendsto g atTop (𝓝 0) := by
    simpa only [g, neg_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hk))).neg
  have hnn (r : ℝ) (hr : r ∈ Ioi a) : 0 ≤ f r := by
    have : 0 ≤ r := ha.trans hr.le
    unfold f
    positivity
  have hInt := integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hd r) hnn hl
  have hA := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r) hnn hl
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioi a)] f :=
    (ae_restrict_mem measurableSet_Ioi).mono hnn
  have hL := ofReal_integral_eq_lintegral_ofReal hInt hnn'
  rw [hA] at hL
  simpa only [f, g, k, zero_sub, neg_neg, div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using hL.symm

def lateralSquare (p : ℝ × ℝ) : ℝ := p.1^2+p.2^2

private theorem lateralSquare_polar (p : ℝ × ℝ) : lateralSquare (polarCoord.symm p) = p.1^2 := by
  change (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 = p.1^2
  rw [show (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 =
      p.1^2 * (Real.sin p.2^2+Real.cos p.2^2) by ring, Real.sin_sq_add_cos_sq, mul_one]

private theorem gaussianPair_polar_density (T : ℝ≥0) (hT : 0 < T)
    (p : ℝ × ℝ) (hr : 0 ≤ p.1) :
    ENNReal.ofReal p.1 * (gaussianPDF 0 T (polarCoord.symm p).1 *
        gaussianPDF 0 T (polarCoord.symm p).2) =
      ENNReal.ofReal (p.1 / (2*Real.pi*(T:ℝ)) * Real.exp (-p.1^2/(2*(T:ℝ)))) := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  let x := (polarCoord.symm p).1
  let y := (polarCoord.symm p).2
  let c := (Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hcc : c*c = (2*Real.pi*(T:ℝ))⁻¹ := by
    unfold c
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by positivity)]
  have hh : x^2+y^2 = p.1^2 := lateralSquare_polar p
  change ENNReal.ofReal p.1 * (gaussianPDF 0 T x * gaussianPDF 0 T y) = _
  simp only [gaussianPDF, gaussianPDFReal, sub_zero]
  change ENNReal.ofReal p.1 * (ENNReal.ofReal (c*Real.exp (-x^2/(2*(T:ℝ)))) *
    ENNReal.ofReal (c*Real.exp (-y^2/(2*(T:ℝ))))) = _
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_pos _).le), ← ENNReal.ofReal_mul hr]
  congr 1
  calc
    _ = p.1 * (c*c) * (Real.exp (-x^2/(2*(T:ℝ))) * Real.exp (-y^2/(2*(T:ℝ)))) := by ring
    _ = _ := by
      rw [hcc, ← Real.exp_add, ← add_div, ← neg_add, hh, ← div_eq_mul_inv]

/-- The squared lateral radius of two independent centered Gaussian
coordinates with variance `T` has the exact exponential tail. -/
theorem gaussianPair_lateralSquare_tail (T : ℝ≥0) (hT : 0 < T) (r : ℝ) (hr : 0 ≤ r) :
    ((gaussianReal 0 T).prod (gaussianReal 0 T)).map lateralSquare (Ioi r) =
      ENNReal.ofReal (Real.exp (-r/(2*(T:ℝ)))) := by
  let M : ℝ × ℝ → ℝ≥0∞ := fun p => gaussianPDF 0 T p.1 * gaussianPDF 0 T p.2
  have hS : Measurable lateralSquare := by unfold lateralSquare; fun_prop
  have hVol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
  let V := lateralSquare ⁻¹' Ioi r
  have hV : MeasurableSet V := hS measurableSet_Ioi
  rw [Measure.map_apply hS measurableSet_Ioi, gaussianReal_of_var_ne_zero _ hT.ne',
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), ← hVol]
  change (volume.withDensity M) V = _
  rw [withDensity_apply _ hV, ← lintegral_indicator hV, ← lintegral_comp_polarCoord_symm]
  let H (s : ℝ) := ENNReal.ofReal (s/(2*Real.pi*(T:ℝ)) * Real.exp (-s^2/(2*(T:ℝ))))
  let J := Ioi (Real.sqrt r)
  let A := Ioo (-Real.pi) Real.pi
  have hP : polarCoord.target = Ioi (0:ℝ) ×ˢ A := rfl
  rw [hP]
  have hFun : Measurable (fun p : ℝ × ℝ => J.indicator H p.1) := by
    exact ((show Measurable H from by unfold H; fun_prop).indicator measurableSet_Ioi).comp measurable_fst
  calc
    _ = ∫⁻ p in Ioi (0:ℝ) ×ˢ A, J.indicator H p.1 := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hpos : 0 < p.1 := hp.1
      have hmem : polarCoord.symm p ∈ V ↔ p.1 ∈ J := by
        change r < lateralSquare (polarCoord.symm p) ↔ Real.sqrt r < p.1
        rw [lateralSquare_polar]
        simpa only [Real.sq_sqrt hr] using (sq_lt_sq₀ (Real.sqrt_nonneg r) hpos.le)
      change ENNReal.ofReal p.1 • V.indicator M (polarCoord.symm p) = J.indicator H p.1
      by_cases hJ : p.1 ∈ J
      · rw [indicator_of_mem (hmem.mpr hJ), indicator_of_mem hJ]
        exact gaussianPair_polar_density T hT p hpos.le
      · rw [indicator_of_notMem (hmem.not.mpr hJ), indicator_of_notMem hJ, smul_zero]
    _ = (∫⁻ s in Ioi (0:ℝ), J.indicator H s) * ENNReal.ofReal (2*Real.pi) := by
      rw [hVol, ← Measure.prod_restrict, lintegral_prod _ hFun.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, A, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2*Real.pi by ring]
      exact lintegral_mul_const _ ((show Measurable H from by unfold H; fun_prop).indicator measurableSet_Ioi)
    _ = ∫⁻ s in J, ENNReal.ofReal (s/(T:ℝ) * Real.exp (-s^2/(2*(T:ℝ)))) := by
      have hJ : J ⊆ Ioi (0:ℝ) := fun s hs => (Real.sqrt_nonneg _).trans_lt hs
      have hm : Measurable H := by unfold H; fun_prop
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hJ,
        ← lintegral_mul_const _ hm]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hs0 : 0 ≤ s := (hJ hs).le
      have hT0 : 0 < (T:ℝ) := by exact_mod_cast hT
      have hm0 : 0 ≤ s/(2*Real.pi*(T:ℝ)) * Real.exp (-s^2/(2*(T:ℝ))) := by positivity
      change H s * ENNReal.ofReal (2*Real.pi) =
        ENNReal.ofReal (s/(T:ℝ) * Real.exp (-s^2/(2*(T:ℝ))))
      unfold H
      rw [← ENNReal.ofReal_mul hm0]
      congr 1
      field_simp [hT0.ne', Real.pi_pos.ne']
    _ = _ := by rw [radial_primitive T hT _ (Real.sqrt_nonneg _), Real.sq_sqrt hr]

/-- The full lateral square measure is exponential with the original
Gaussian variance, so it may be composed with an independent axial
coordinate on the same product. -/
theorem gaussianPair_lateralSquare_eq_expMeasure (T : ℝ≥0) (hT : 0 < T) :
    ((gaussianReal 0 T).prod (gaussianReal 0 T)).map lateralSquare =
      expMeasure ((2*(T:ℝ))⁻¹) := by
  let ν := (gaussianReal 0 T).prod (gaussianReal 0 T)
  let P := ν.map lateralSquare
  let k : ℝ := (2*(T:ℝ))⁻¹
  let Q := expMeasure k
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hk : 0 < k := by unfold k; positivity
  have hm : Measurable lateralSquare := by unfold lateralSquare; fun_prop
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hk
  change P = Q
  apply Measure.eq_of_cdf
  ext r
  rw [show Q = expMeasure k from rfl, cdf_expMeasure_eq hk, cdf_eq_real]
  by_cases hr : 0 ≤ r
  · have hTail : P (Ioi r) = ENNReal.ofReal (Real.exp (-r/(2*(T:ℝ)))) :=
      gaussianPair_lateralSquare_tail T hT r hr
    rw [ite_eq_left hr, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      Measure.real, hTail, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 2
    dsimp [k]
    ring
  · rw [ite_eq_right hr, Measure.real]
    change (ν.map lateralSquare (Iic r)).toReal = 0
    rw [Measure.map_apply hm measurableSet_Iic,
      show lateralSquare ⁻¹' Iic r = ∅ by
        apply Set.eq_empty_iff_forall_notMem.2
        intro p hp
        have hp0 : 0 ≤ lateralSquare p := by unfold lateralSquare; positivity
        exact hr (hp0.trans hp), measure_empty, ENNReal.toReal_zero]

end WP.Probability.Wiener
