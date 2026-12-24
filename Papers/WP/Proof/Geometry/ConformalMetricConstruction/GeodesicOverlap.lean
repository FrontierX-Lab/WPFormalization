import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicCovectors
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicLocalODE
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveSpeed
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Transport of the original conformal geodesic equation across atlas overlaps. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function InnerProductSpace Set
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

include w in
private theorem original_overlap_deriv_ne_zero (i j : ℕ) {z : ℂ}
    (hz : z ∈ ((A.chart i).symm.trans (A.chart j)).source) :
    deriv ((A.chart i).symm.trans (A.chart j)) z ≠ 0 := by
  intro h
  have hInside := hz
  rw [OpenPartialHomeomorph.trans_source] at hInside
  have hzI : z ∈ (A.chart i).target := hInside.1
  have hW := w.transition i j z hz
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hW
  exact (w.positive i z hzI).ne' hW

private theorem original_half_log_overlap (i j : ℕ) {z : ℂ}
    (hz : z ∈ ((A.chart i).symm.trans (A.chart j)).source) :
    let T := (A.chart i).symm.trans (A.chart j)
    halfLogWeight w i z = halfLogWeight w j (T z) + Real.log (‖deriv T z‖ ^ 2) / 2 := by
  intro T
  have hW : w.weight i z = w.weight j (T z) * ‖deriv T z‖ ^ 2 := w.transition i j z hz
  have hInside := hz
  rw [OpenPartialHomeomorph.trans_source] at hInside
  have hT : T z ∈ (A.chart j).target := (A.chart j).map_source hInside.2
  unfold halfLogWeight
  rw [hW, Real.log_mul (w.positive j (T z) hT).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (original_overlap_deriv_ne_zero w i j hz)))]
  ring

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The original ODE transforms by the actual holomorphic chart transition.
The second derivative term is the differentiation of the same coordinate
velocity, and all weights come from the original atlas transition law. -/
theorem geodesicAcceleration_chart_transition (hw : SmoothWeight M w) (i j : ℕ) {z v : ℂ}
    (hz : z ∈ ((A.chart i).symm.trans (A.chart j)).source) :
    let T := (A.chart i).symm.trans (A.chart j)
    geodesicAcceleration w j (T z) (deriv T z * v) =
      deriv (deriv T) z * v ^ 2 + deriv T z * geodesicAcceleration w i z v := by
  intro T
  let d := deriv T z
  let d₂ := deriv (deriv T) z
  let l := halfLogWeight w j
  let hLog (q : ℂ) := Real.log (‖deriv T q‖ ^ 2) / 2
  have hAT := analytic_chart_transition (A := A) i j
  have hA : AnalyticAt ℂ T z := ((hAT z hz).contDiffAt (T.open_source.mem_nhds hz)).analyticAt
  have hD : DifferentiableAt ℂ T z := hA.differentiableAt
  have hD' : DifferentiableAt ℂ (deriv T) z := hA.deriv.differentiableAt
  have hDn : d ≠ 0 := original_overlap_deriv_ne_zero w i j hz
  have hInside := hz
  rw [OpenPartialHomeomorph.trans_source] at hInside
  have hT : T z ∈ (A.chart j).target := (A.chart j).map_source hInside.2
  have hLj : DifferentiableAt ℝ l (T z) := by
    have hwj := ((hw j (T z) hT).contDiffAt
      ((A.chart j).open_target.mem_nhds hT)).differentiableAt (by simp)
    change DifferentiableAt ℝ (fun q ↦ Real.log (w.weight j q) / 2) (T z)
    simpa only [div_eq_mul_inv] using
      (hwj.log (w.positive j _ hT).ne').mul_const ((2 : ℝ)⁻¹)
  have hLQ : DifferentiableAt ℝ hLog z := by
    have hSq := ((hD'.restrictScalars ℝ).hasFDerivAt.norm_sq).differentiableAt
    simpa only [hLog, div_eq_mul_inv] using
      (hSq.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hDn))).mul_const ((2 : ℝ)⁻¹)
  have hEq : halfLogWeight w i =ᶠ[𝓝 z] (l ∘ T + hLog) := by
    filter_upwards [T.open_source.mem_nhds hz] with q hq
    exact original_half_log_overlap w i j hq
  have hCoeff : complexCoefficient (fderiv ℝ (halfLogWeight w i) z) =
      d * complexCoefficient (fderiv ℝ l (T z)) + d₂ / d := by
    rw [hEq.fderiv_eq, fderiv_add (hLj.comp z (hD.restrictScalars ℝ)) hLQ,
      complexCoefficient_add, fderiv_comp z hLj (hD.restrictScalars ℝ),
      real_fderiv_holomorphic_mul hD, complexCoefficient_comp_mul,
      complexCoefficient_halfLog_norm_sq hD' hDn]
  rw [geodesicAcceleration_eq_complexCoefficient,
    geodesicAcceleration_eq_complexCoefficient, hCoeff]
  change -(d * v) ^ 2 * complexCoefficient (fderiv ℝ l (T z)) =
    d₂ * v ^ 2 + d * (-(v ^ 2) * (d * complexCoefficient (fderiv ℝ l (T z)) + d₂ / d))
  field_simp [hDn]
  ring

/-- Transport a solution germ to the same curve and its actual transported
velocity in the next original chart. At a splice, local uniqueness can
therefore compare the two true coordinate trajectories. -/
theorem hasDerivAt_chartGeodesicSpray_transition (hw : SmoothWeight M w) (i j : ℕ)
    {α : ℝ → ℂ × ℂ} {t : ℝ}
    (ht : (α t).1 ∈ ((A.chart i).symm.trans (A.chart j)).source)
    (hα : HasDerivAt α (chartGeodesicSpray w i (α t)) t) :
    let T := (A.chart i).symm.trans (A.chart j)
    let β (s : ℝ) := (T (α s).1, deriv T (α s).1 * (α s).2)
    HasDerivAt β (chartGeodesicSpray w j (β t)) t := by
  intro T β
  let z (s : ℝ) := (α s).1
  let v (s : ℝ) := (α s).2
  have hZ : HasDerivAt z (v t) t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hα
  have hV : HasDerivAt v (geodesicAcceleration w i (z t) (v t)) t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hα
  have hAT := analytic_chart_transition (A := A) i j
  have hA : AnalyticAt ℂ T (z t) :=
    ((hAT (z t) ht).contDiffAt (T.open_source.mem_nhds ht)).analyticAt
  have hDer := (hA.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hZ
  have hDer₁ : HasDerivAt (T ∘ z) (deriv T (z t) * v t) t := by
    convert hDer using 1
    change deriv T (z t) * v t = v t * deriv T (z t)
    exact mul_comm _ _
  have hDer₂ :=
    (hA.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hZ
  have hDer₂' : HasDerivAt (deriv T ∘ z) (deriv (deriv T) (z t) * v t) t := by
    convert hDer₂ using 1
    change deriv (deriv T) (z t) * v t = v t * deriv (deriv T) (z t)
    exact mul_comm _ _
  have hEq := geodesicAcceleration_chart_transition w hw i j (z := z t) (v := v t) ht
  have hValue :
      (deriv (deriv T) (z t) * v t) * v t +
          deriv T (z t) * geodesicAcceleration w i (z t) (v t) =
        geodesicAcceleration w j (T (z t)) (deriv T (z t) * v t) := by
    rw [hEq]
    ring
  have hNewV : HasDerivAt (fun s ↦ deriv T (z s) * v s)
      (geodesicAcceleration w j (T (z t)) (deriv T (z t) * v t)) t :=
    hValue ▸ hDer₂'.mul hV
  exact hDer₁.prodMk hNewV

end WP.V5.Geometry.ConformalNormal.MetricConstruction
