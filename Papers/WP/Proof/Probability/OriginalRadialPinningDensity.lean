import Papers.WP.Proof.Probability.GaussianRadialWiener
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exact positive-height radial transition written as a quadratic
entrance mass times a continuous right-limit coefficient. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal Topology

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

/-- Divide the original shifted radial heat density by the quadratic
terminal factor. -/
def radialEndpointCoefficient (T : ℝ≥0) (x y : ℝ) : ℝ :=
  (gaussianPDFReal x T y-gaussianPDFReal (-x) T y)/(x*y)

private theorem gaussian_reflect_factor (T : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal (-x) T y = gaussianPDFReal x T y * Real.exp (-2*x*y/(T:ℝ)) := by
  have hArg : -(y-(-x))^2/(2*(T:ℝ)) =
      -(y-x)^2/(2*(T:ℝ)) + (-2*x*y/(T:ℝ)) := by ring
  unfold gaussianPDFReal
  rw [hArg, Real.exp_add]
  ring

private theorem gaussianPDFReal_deriv_zero (T : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal x T) ((x/(T:ℝ))*gaussianPDFReal x T 0) 0 := by
  let c := (Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹
  have hArg : HasDerivAt (fun y : ℝ => -(y-x)^2/(2*(T:ℝ))) (x/(T:ℝ)) 0 := by
    have hSub : HasDerivAt (fun y : ℝ => y-x) 1 0 := (hasDerivAt_id (0:ℝ)).sub_const x
    convert (hSub.pow 2).neg.div_const (2*(T:ℝ)) using 1 <;> norm_num <;> ring
  have h := hArg.exp.const_mul c
  convert h using 1
  · rfl
  · unfold gaussianPDFReal c
    ring

private theorem gaussianPDFReal_reflect_zero (T : ℝ≥0) (x : ℝ) :
    gaussianPDFReal (-x) T 0 = gaussianPDFReal x T 0 := by
  rw [gaussian_reflect_factor]
  simp

/-- The original killed radial transition has the exact three-dimensional
Gaussian heat coefficient at terminal height zero. -/
theorem tendsto_radialEndpointCoefficient_right (T : ℝ≥0) (x : ℝ) (hx : 0 < x) :
    Tendsto (radialEndpointCoefficient T x) (𝓝[>] 0) (𝓝 ((2/(T:ℝ))*gaussianPDFReal x T 0)) := by
  let f (y : ℝ) := gaussianPDFReal x T y-gaussianPDFReal (-x) T y
  have hDeriv : HasDerivAt f ((2*x/(T:ℝ))*gaussianPDFReal x T 0) 0 := by
    have h := (gaussianPDFReal_deriv_zero T x).sub (gaussianPDFReal_deriv_zero T (-x))
    convert h using 1
    rw [gaussianPDFReal_reflect_zero]
    ring
  have h0 : f 0 = 0 := by unfold f; rw [gaussianPDFReal_reflect_zero,sub_self]
  have hSlope : Tendsto (fun y => y⁻¹ * f y) (𝓝[>] 0)
      (𝓝 ((2*x/(T:ℝ))*gaussianPDFReal x T 0)) := by
    simpa only [zero_add,h0,sub_zero,smul_eq_mul] using hDeriv.tendsto_slope_zero_right
  have hMul := (tendsto_const_nhds (x := x⁻¹)).mul hSlope
  have hOut : x⁻¹ * ((2*x/(T:ℝ))*gaussianPDFReal x T 0) =
      (2/(T:ℝ))*gaussianPDFReal x T 0 := by
    field_simp [hx.ne']
  rw [hOut] at hMul
  convert hMul using 1
  funext y
  unfold radialEndpointCoefficient f
  rw [div_eq_mul_inv,mul_inv]
  ring

/-- The quadratic terminal coefficient has a bound uniform over every
positive starting height. It is the precise domination needed for
pinning the terminal radial ball. -/
theorem radialEndpointCoefficient_bounds (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ radialEndpointCoefficient T x y ∧
      radialEndpointCoefficient T x y ≤
        (2/(T:ℝ))*(Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹ := by
  let q := -2*x*y/(T:ℝ)
  let c := (Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹
  have hTreal : 0 < (T:ℝ) := by exact_mod_cast hT
  have hxy := mul_pos hx hy
  have hq : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hxy]) hTreal.le
  have hExp : Real.exp q ≤ 1 := Real.exp_le_one_iff.mpr hq
  have hQuotNonneg : 0 ≤ (1-Real.exp q)/(x*y) := div_nonneg (sub_nonneg.mpr hExp) hxy.le
  have hQuot : (1-Real.exp q)/(x*y) ≤ 2/(T:ℝ) := by
    apply (div_le_iff₀ hxy).mpr
    have h := Real.add_one_le_exp q
    have he : 2/(T:ℝ)*(x*y) = -q := by unfold q; ring
    rw [he]
    linarith only [h]
  have he : radialEndpointCoefficient T x y =
      gaussianPDFReal x T y * ((1-Real.exp q)/(x*y)) := by
    unfold radialEndpointCoefficient
    rw [gaussian_reflect_factor]
    unfold q
    ring
  have hPdf : gaussianPDFReal x T y ≤ c := by
    unfold gaussianPDFReal c
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hNonneg : 0 ≤ gaussianPDFReal x T y := gaussianPDFReal_nonneg _ _ _
  rw [he]
  exact ⟨mul_nonneg hNonneg hQuotNonneg, (mul_le_mul hPdf hQuot hQuotNonneg (by positivity)).trans_eq
    (mul_comm c (2/(T:ℝ)))⟩

/-- On its original positive endpoint space, the actual shifted
three-coordinate radius has the exact quadratic entrance decomposition. -/
theorem original_shiftedRadial_endpoint_quadraticDensity (T : ℝ≥0) (hT : 0 < T)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    radialWienerCoordinatesLaw.map (fun B => ‖v+originalWienerVector T B‖) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun y =>
        ENNReal.ofReal (y^2 * radialEndpointCoefficient T ‖v‖ y)) := by
  let x := ‖v‖
  have hx : 0 < x := norm_pos_iff.mpr hv
  have hf : Measurable (fun y => gaussianPDF x T y-gaussianPDF (-x) T y) :=
    (measurable_gaussianPDF _ _).sub (measurable_gaussianPDF _ _)
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (y/x)) := by fun_prop
  rw [originalWienerVector_radial_transition T hT v hv, killedWienerEndpoint_eq_withDensity T hT x hx.le,
    ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume)), ← withDensity_mul _ hf hg]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  have hy' : 0 < y := hy
  have hNonneg : 0 ≤ gaussianPDFReal x T y-gaussianPDFReal (-x) T y := by
    have h := (radialEndpointCoefficient_bounds T hT x y hx hy').1
    simpa using (le_div_iff₀ (mul_pos hx hy')).mp h
  change (ENNReal.ofReal (gaussianPDFReal x T y)-ENNReal.ofReal (gaussianPDFReal (-x) T y)) *
    ENNReal.ofReal (y/x) = ENNReal.ofReal (y^2*radialEndpointCoefficient T x y)
  rw [← ENNReal.ofReal_sub _ (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hNonneg]
  congr 1
  unfold radialEndpointCoefficient
  field_simp [hx.ne', hy'.ne']

end WP.Probability.Wiener
