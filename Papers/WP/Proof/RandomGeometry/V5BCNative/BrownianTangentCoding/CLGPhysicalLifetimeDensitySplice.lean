import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGFiniteMinimumKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPhysicalDensityFactors
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGPlanePhysicalWindowDensity

/-! Compose the two exterior-window densities on the same physical
window product and Lebesgue measure of their minimum. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

open WP.V5.Brownian.Classical

/-- The finite heat and positive minimum factors, including their exact
zero extension, agree with the plane factor times the printed density. -/
theorem clgFiniteMinimumHeat_eq_plane_mul_printed
    (T s : ℝ≥0) (hT : 0 < T) (hs : 0 < s) (x y z : ℝ) :
    ((radialPinningHeat T 0)⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s x y)) *
        clgFiniteMinimumDensity s x y z =
      clgPlaneExteriorMinimumDensity x y z *
        ENNReal.ofReal (clgPrintedLifetimeDensity (T : ℝ) (s : ℝ) x y z) := by
  by_cases hz : z ∈ Ioo 0 (min x y)
  · have hzx : z < x := hz.2.trans_le (min_le_left x y)
    have hzy : z < y := hz.2.trans_le (min_le_right x y)
    have hx : 0 < x := hz.1.trans hzx
    have hy : 0 < y := hz.1.trans hzy
    have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
    have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
    have hGap : 0 < x+y-2*z := by linarith only [hzx, hzy]
    have hDen : 0 < 1-positiveBridgeMinimumAntiderivative s x y 0 := by
      simp only [positiveBridgeMinimumAntiderivative, sub_zero]
      apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hx) hy) hsR
    have hMinimum : 0 ≤ positiveBridgeMinimumRawDensity s x y z /
        (1-positiveBridgeMinimumAntiderivative s x y 0) := by
      unfold positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
      exact div_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hGap.le) hsR.le)
          (Real.exp_pos _).le) hDen.le
    have hPlane : 0 ≤ (x+y-2*z)/(x*y) :=
      div_nonneg hGap.le (mul_nonneg hx.le hy.le)
    have hPlaneEq : (x+y-2*z)/(x*y) = 1/x+1/y-2*z/(x*y) := by
      field_simp [hx.ne', hy.ne']
      ring
    have hHeatRaw : 0 < (2/(T:ℝ))*gaussianPDFReal 0 T 0 :=
      mul_pos (div_pos (by norm_num) hTR) (gaussianPDFReal_pos 0 T 0 hT.ne')
    have hHeat : 0 < (radialPinningHeat T 0).toReal := by
      unfold radialPinningHeat
      rw [ENNReal.toReal_ofReal hHeatRaw.le]
      exact hHeatRaw
    have hHeatFinite : radialPinningHeat T 0 ≠ ⊤ := by
      unfold radialPinningHeat
      exact ENNReal.ofReal_ne_top
    have hWeight :
        (radialPinningHeat T 0)⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s x y) =
          ENNReal.ofReal (radialEndpointCoefficient s x y / (radialPinningHeat T 0).toReal) := by
      rw [ENNReal.ofReal_div_of_pos hHeat, div_eq_mul_inv,
        ENNReal.ofReal_toReal hHeatFinite, mul_comm]
    have hReal :
        (radialEndpointCoefficient s x y / (radialPinningHeat T 0).toReal) *
          (positiveBridgeMinimumRawDensity s x y z /
            (1-positiveBridgeMinimumAntiderivative s x y 0)) =
          ((x+y-2*z)/(x*y)) * clgPrintedLifetimeDensity (T:ℝ) (s:ℝ) x y z := by
      calc
        _ = clgPrintedLifetimeDensity (T:ℝ) (s:ℝ) x y z * (1/x+1/y-2*z/(x*y)) :=
          (clgPrintedLifetimeDensity_mul_planeMinimum_eq T s hT hs x y z hz.1 hz.2).symm
        _ = _ := by rw [← hPlaneEq, mul_comm]
    simp only [clgFiniteMinimumDensity, clgPlaneExteriorMinimumDensity, indicator_of_mem hz]
    rw [hWeight, ← ENNReal.ofReal_mul' hMinimum, hReal, ENNReal.ofReal_mul hPlane]
  · simp only [clgFiniteMinimumDensity, clgPlaneExteriorMinimumDensity, indicator_of_notMem hz,
      mul_zero, zero_mul]

/-- Reweight the actual plane readout once both original readouts have
their physical densities over the common BES-window product. -/
theorem clgFiniteLifetimeReadout_eq_plane_withDensity_of_exteriorMinimum_law
    (hEscape : ClassicalRadialWienerEscapes)
    (Λ : ℝ) (hΛ : 0 < Λ) (a s b : ℝ≥0)
    (ha : 0 < a) (hs : 0 < s) (hb : 0 < b) (hT : a+s+b = (Λ^4).toNNReal)
    (hFinite : (scaledExcursionRadialBridgeLaw Λ).toMeasure.map
        (clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ)) =
      ((radialWienerCoordinatesLaw.map (clgRadialWienerWindow a)).prod
        ((radialWienerCoordinatesLaw.map (clgRadialWienerWindow b)).prod
          (volume : Measure ℝ))).withDensity
        (fun p : CLGLifetimeTriplet (a:ℝ) (b:ℝ) =>
          ((radialPinningHeat (a+s+b) 0)⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s
            (clgWindowFinalHeight a p.1) (clgWindowFinalHeight b p.2.1))) *
          clgFiniteMinimumDensity s (clgWindowFinalHeight a p.1)
            (clgWindowFinalHeight b p.2.1) p.2.2)) :
    (scaledExcursionRadialBridgeLaw Λ).toMeasure.map
        (clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ)) =
      ((originalPlaneTransientLifetimeLaw hEscape).toMeasure.map
        (clgPlaneLifetimeReadout (a:ℝ) (b:ℝ))).withDensity
        (fun p : CLGLifetimeTriplet (a:ℝ) (b:ℝ) =>
          ENNReal.ofReal (clgPrintedLifetimeDensity (Λ^4) (Λ^4-((a:ℝ)+(b:ℝ)))
            (clgWindowFinalHeight a p.1) (clgWindowFinalHeight b p.2.1) p.2.2)) := by
  let T := a+s+b
  let X := CLGLifetimeTriplet (a:ℝ) (b:ℝ)
  let μ : Measure X := (radialWienerCoordinatesLaw.map (clgRadialWienerWindow a)).prod
    ((radialWienerCoordinatesLaw.map (clgRadialWienerWindow b)).prod (volume : Measure ℝ))
  let x (p : X) := clgWindowFinalHeight a p.1
  let y (p : X) := clgWindowFinalHeight b p.2.1
  let z (p : X) := p.2.2
  let E : Set X := {p | 0 < z p ∧ z p < min (x p) (y p)}
  let plane (p : X) := clgPlaneExteriorMinimumDensity (x p) (y p) (z p)
  let finite (p : X) :=
    ((radialPinningHeat T 0)⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s (x p) (y p))) *
      clgFiniteMinimumDensity s (x p) (y p) (z p)
  let printed (p : X) :=
    ENNReal.ofReal (clgPrintedLifetimeDensity (Λ^4) (Λ^4-((a:ℝ)+(b:ℝ))) (x p) (y p) (z p))
  have hTime : (T:ℝ) = Λ^4 := by
    change (↑(a+s+b):ℝ) = Λ^4
    rw [hT, Real.coe_toNNReal _ (pow_pos hΛ 4).le]
  have hGap : (s:ℝ) = Λ^4-((a:ℝ)+(b:ℝ)) := by
    have h := hTime
    dsimp only [T] at h
    rw [NNReal.coe_add, NNReal.coe_add] at h
    linarith only [h]
  have hTpos : 0 < T := add_pos (add_pos ha hs) hb
  have hx : Measurable x := (ContinuousMap.measurable_eval _).comp measurable_fst
  have hy : Measurable y := (ContinuousMap.measurable_eval _).comp measurable_snd.fst
  have hz : Measurable z := measurable_snd.snd
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const hz).inter (measurableSet_lt hz (hx.min hy))
  have hPlane : Measurable plane := by
    let g (p : X) := ENNReal.ofReal ((x p+y p-2*z p)/(x p*y p))
    have hg : Measurable g :=
      (((hx.add hy).sub (measurable_const.mul hz)).div (hx.mul hy)).ennreal_ofReal
    have hEq : plane = E.indicator g := by
      funext p
      by_cases hp : p ∈ E
      · have hp' : z p ∈ Ioo 0 (min (x p) (y p)) := hp
        simp only [plane, clgPlaneExteriorMinimumDensity, indicator_of_mem hp',
          indicator_of_mem hp, g]
      · have hp' : z p ∉ Ioo 0 (min (x p) (y p)) := hp
        simp only [plane, clgPlaneExteriorMinimumDensity, indicator_of_notMem hp',
          indicator_of_notMem hp]
    rw [hEq]
    exact hg.indicator hE
  have hPrinted : Measurable printed := by
    let g (p : X) := ENNReal.ofReal (((T:ℝ)/(s:ℝ))*Real.sqrt ((T:ℝ)/(s:ℝ)) *
      Real.exp (-(x p+y p-2*z p)^2/(2*(s:ℝ))))
    have hSum : Measurable (fun p : X => x p+y p-2*z p) :=
      (hx.add hy).sub (measurable_const.mul hz)
    have hExponent : Measurable (fun p : X => -(x p+y p-2*z p)^2/(2*(s:ℝ))) :=
      (hSum.pow_const (2:ℕ)).neg.div_const _
    have hg : Measurable g :=
      (measurable_const.mul (Real.continuous_exp.measurable.comp hExponent)).ennreal_ofReal
    have hEq : printed = E.indicator g := by
      funext p
      have hTR : 0 < (T:ℝ) := by exact_mod_cast hTpos
      have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
      unfold printed
      rw [← hGap, ← hTime, clgPrintedLifetimeDensity_eq _ _ _ _ _ hTR hsR]
      by_cases hp : p ∈ E
      · have hp' : 0 < z p ∧ z p < min (x p) (y p) := hp
        simp only [clgLifetimeDensity, if_pos hp', indicator_of_mem hp, g]
      · have hp' : ¬ (0 < z p ∧ z p < min (x p) (y p)) := hp
        simp only [clgLifetimeDensity, if_neg hp', indicator_of_notMem hp, ENNReal.ofReal_zero]
    rw [hEq]
    exact hg.indicator hE
  have hProduct : finite = plane * printed := by
    funext p
    change finite p = plane p * printed p
    unfold printed
    rw [← hGap, ← hTime]
    exact clgFiniteMinimumHeat_eq_plane_mul_printed T s hTpos hs (x p) (y p) (z p)
  have hA : (scaledExcursionRadialBridgeLaw Λ).toMeasure.map
      (clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ)) = μ.withDensity finite := hFinite
  have hQ : (originalPlaneTransientLifetimeLaw hEscape).toMeasure.map
      (clgPlaneLifetimeReadout (a:ℝ) (b:ℝ)) = μ.withDensity plane :=
    clgPlaneLifetimeReadout_exteriorMinimum_law hEscape a b ha hb
  change (scaledExcursionRadialBridgeLaw Λ).toMeasure.map
      (clgFiniteLifetimeReadout (Λ^4) (a:ℝ) (b:ℝ)) =
    ((originalPlaneTransientLifetimeLaw hEscape).toMeasure.map
      (clgPlaneLifetimeReadout (a:ℝ) (b:ℝ))).withDensity printed
  rw [hA, hQ, ← withDensity_mul μ hPlane hPrinted, hProduct]

end WP.V5.Brownian.TangentCoding
