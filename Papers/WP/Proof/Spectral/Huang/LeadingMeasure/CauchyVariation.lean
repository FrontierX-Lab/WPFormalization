import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! An integrable second scale derivative of the original Cauchy density. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
-- Each scale derivative expands the same rational kernel.
set_option linter.style.setOption false
set_option maxHeartbeats 2000000

namespace WP.V5.Spectral.LeadingMeasure
open Set Filter MeasureTheory
open scoped Topology

/-- The Cauchy density on the positive scale half-line. -/
def cauchyScaleDensity (s x : ℝ) : ℝ := s / (Real.pi * (s^2+x^2))

/-- The first derivative with respect to the actual Cauchy scale. -/
def cauchyScaleDerivative (s x : ℝ) : ℝ := (x^2-s^2) / (Real.pi * (s^2+x^2)^2)

/-- The second derivative with respect to the actual Cauchy scale. -/
def cauchyScaleCurvature (s x : ℝ) : ℝ := 2*s*(s^2-3*x^2) / (Real.pi * (s^2+x^2)^3)

theorem hasDerivAt_cauchyScaleDensity (s x : ℝ) (hs : 0 < s) :
    HasDerivAt (fun u => cauchyScaleDensity u x) (cauchyScaleDerivative s x) s := by
  have h : HasDerivAt (fun u : ℝ => u^2+x^2) (2*s) s := by
    simpa [Pi.pow_apply] using ((hasDerivAt_id s).pow 2).add_const (x^2)
  have h' := (hasDerivAt_id s).div (h.const_mul Real.pi) (by positivity)
  convert h' using 1
  · rfl
  · unfold cauchyScaleDerivative
    dsimp only [id_eq]
    field_simp [Real.pi_ne_zero, show s^2+x^2 ≠ 0 by positivity]
    ring

theorem hasDerivAt_cauchyScaleDerivative (s x : ℝ) (hs : 0 < s) :
    HasDerivAt (fun u => cauchyScaleDerivative u x) (cauchyScaleCurvature s x) s := by
  have h : HasDerivAt (fun u : ℝ => u^2+x^2) (2*s) s := by
    simpa [Pi.pow_apply] using ((hasDerivAt_id s).pow 2).add_const (x^2)
  have h₀ : HasDerivAt (fun u : ℝ => x^2-u^2) (-2*s) s := by
    simpa [Pi.pow_apply] using ((hasDerivAt_id s).pow 2).const_sub (x^2)
  have h' := h₀.div ((h.pow 2).const_mul Real.pi) (by change Real.pi * (s^2+x^2)^2 ≠ 0; positivity)
  convert h' using 1
  · rfl
  · unfold cauchyScaleCurvature
    simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
    field_simp [Real.pi_ne_zero, show s^2+x^2 ≠ 0 by positivity]
    ring

private def curvaturePrimitive (s x : ℝ) : ℝ := (2*s/Real.pi) * (x / (s^2+x^2)^2)

private theorem hasDerivAt_curvaturePrimitive (s x : ℝ) (hs : 0 < s) :
    HasDerivAt (curvaturePrimitive s) (cauchyScaleCurvature s x) x := by
  have h : HasDerivAt (fun y : ℝ => s^2+y^2) (2*x) x := by
    simpa [Pi.pow_apply] using ((hasDerivAt_id x).pow 2).const_add (s^2)
  have h' := ((hasDerivAt_id x).div (h.pow 2)
    (by change (s^2+x^2)^2 ≠ 0; positivity)).const_mul (2*s/Real.pi)
  convert h' using 1
  · rfl
  · unfold cauchyScaleCurvature
    simp only [Pi.pow_apply, Nat.reduceSub, pow_one, id_eq]
    field_simp [Real.pi_ne_zero, show s^2+x^2 ≠ 0 by positivity]
    ring

private theorem curvaturePrimitive_tendsto (s : ℝ) (hs : 0 < s) :
    Tendsto (curvaturePrimitive s) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := ((hi.pow 3).const_mul (2*s/Real.pi)).div
    (((hi.const_mul s).pow 2).const_add 1 |>.pow 2) (by norm_num)
  simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    one_pow, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold curvaturePrimitive
  have hp : s^2+x^2 ≠ 0 := by positivity
  change (2*s/Real.pi * x⁻¹^3) / (1 + (s*x⁻¹)^2)^2 =
    2*s/Real.pi * (x / (s^2+x^2)^2)
  have hq : 1 + (s*x⁻¹)^2 ≠ 0 := by positivity
  field_simp [hx.ne',hp,hq,Real.pi_ne_zero]
  ring

/-- Absolute integrability and the exact budget required for the symmetric
second-difference estimates in Huang (5.8). -/
theorem cauchyScaleCurvature_integrable_bound (s : ℝ) (hs : 0 < s) :
    Integrable (cauchyScaleCurvature s) ∧
      (∫ x : ℝ, |cauchyScaleCurvature s x|) ≤ 3 / (2 * s^2) := by
  let a := s / Real.sqrt 3
  let F := curvaturePrimitive s
  let D := cauchyScaleCurvature s
  have ha : 0 < a := by dsimp [a]; positivity
  have hsq : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  have hA : s^2 = 3*a^2 := by
    unfold a
    rw [div_pow, hsq]
    ring
  have hDeriv x : HasDerivAt F (D x) x := hasDerivAt_curvaturePrimitive s x hs
  have hF : Tendsto F atTop (𝓝 0) := curvaturePrimitive_tendsto s hs
  have hD : Continuous D := by
    unfold D cauchyScaleCurvature
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
  have hNonneg x (hx : x ∈ Ioc 0 a) : 0 ≤ D x := by
    have hx₀ := hx.1
    have hxa := hx.2
    unfold D cauchyScaleCurvature
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    nlinarith only [hA, hx₀, hxa, mul_nonneg (sub_nonneg.mpr hxa) (by positivity : 0 ≤ a + x)]
  have hNonpos x (hx : x ∈ Ioi a) : D x ≤ 0 := by
    have hxa : a < x := hx
    have hx₀ : 0 < x := ha.trans hxa
    unfold D cauchyScaleCurvature
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    nlinarith only [hA, hxa, hx₀, mul_nonneg (sub_nonneg.mpr hxa.le) (by positivity : 0 ≤ x + a)]
  have hMid : IntervalIntegrable D volume 0 a := hD.intervalIntegrable _ _
  have hTail : IntegrableOn D (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hDeriv x) hNonpos hF
  have hMidInt : (∫ x in Ioc (0 : ℝ) a, D x) = F a - F 0 := by
    rw [← intervalIntegral.integral_of_le ha.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x) hMid
  have hTailInt : (∫ x in Ioi a, D x) = 0 - F a :=
    integral_Ioi_of_hasDerivAt_of_nonpos' (fun x _ => hDeriv x) hNonpos hF
  have hEven x : D (-x) = D x := by unfold D cauchyScaleCurvature; rw [neg_sq]
  have hUnion : Ioc (0:ℝ) a ∪ Ioi a = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha.le
  have hPosInt : IntegrableOn D (Ioi 0) := by
    rw [← hUnion]
    exact (hMid.1).union hTail
  have hNegInt : IntegrableOn D (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio (μ := volume) (f := D) (b := 0)).mpr
    have hPos' : IntegrableOn D (Ioi (-(0 : ℝ))) volume := by simpa only [neg_zero] using hPosInt
    simpa only [hEven] using hPos'.comp_neg_Iio
  have hAll : Integrable D := integrableOn_univ.mp (by simpa using hNegInt.union hPosInt)
  have hHalf : (∫ x in Ioi (0:ℝ), |D x|) = 2 * F a := by
    rw [← hUnion, setIntegral_union (by simp [Set.disjoint_left]) measurableSet_Ioi
      hMid.1.abs hTail.abs]
    have h1 : (∫ x in Ioc (0:ℝ) a, |D x|) = ∫ x in Ioc (0:ℝ) a, D x :=
      setIntegral_congr_fun measurableSet_Ioc (fun x hx => abs_of_nonneg (hNonneg x hx))
    have h2 : (∫ x in Ioi a, |D x|) = -(∫ x in Ioi a, D x) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => abs_of_nonpos (hNonpos x hx))
    rw [h1,h2,hMidInt,hTailInt]
    simp only [F,curvaturePrimitive,zero_div,mul_zero,sub_zero,zero_sub,neg_neg]
    ring
  have hWhole : (∫ x : ℝ, |D x|) = 4 * F a := by
    rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hAll.abs, compl_Ioi]
    have hRefl := integral_comp_neg_Ioi (f := fun x => |D x|) (c := 0)
    simp only [neg_zero,hEven] at hRefl
    rw [← hRefl,hHalf]
    ring
  refine ⟨hAll,?_⟩
  change (∫ x : ℝ, |D x|) ≤ 3/(2*s^2)
  rw [hWhole]
  have hEval : 4*F a = 9/(2*Real.pi*Real.sqrt 3*s^2) := by
    unfold F curvaturePrimitive
    have hA' : a^2 = s^2/3 := by linarith only [hA]
    rw [hA']
    unfold a
    field_simp [hs.ne',hsqrt.ne',Real.pi_ne_zero,show s^2+s^2/3 ≠ 0 by positivity]
    ring
  rw [hEval]
  have hS : 1 ≤ Real.sqrt 3 := by nlinarith only [hsqrt,hsq]
  have hPi : 3 ≤ Real.pi * Real.sqrt 3 := by
    calc
      _ ≤ Real.pi := Real.pi_gt_three.le
      _ ≤ _ := le_mul_of_one_le_right Real.pi_pos.le hS
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hPi) (sq_nonneg s)]

end WP.V5.Spectral.LeadingMeasure
