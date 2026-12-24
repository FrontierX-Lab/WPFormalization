import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalAngularJacobi
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.JacobiComparison

/-! Comparison of the actual angular Jacobi coefficient across the original conformal atlas. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function Metric Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

def originalNormalAngularCoefficient (p : M) (v : ℂ) (a : ℝ) : ℝ :=
  normalAngularCoefficientInChart w p v (chartIndex A (exponential w p (a • v))) a

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

private theorem coeff_eq_in_chart_of_has_two_charts
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) {i j : ℕ}
    {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • v) ∈ (A.chart i).source)
    (hj : exponential w p (t • v) ∈ (A.chart j).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    normalAngularCoefficientInChart w p v j t = normalAngularCoefficientInChart w p v i t := by
  let Zi := originalNormalVariation w p v (I * v) i
  let Zj := originalNormalVariation w p v (I * v) j
  let d := deriv ((A.chart i).symm.trans (A.chart j)) (Zi (t, 0))
  have hv' : t • (v + (0 : ℝ) • (I * v)) ∈ (tangentBall w p r : Set ℂ) := by
    simpa only [zero_smul, add_zero] using hv
  have hi' : exponential w p (t • (v + (0 : ℝ) • (I * v))) ∈ (A.chart i).source := by
    simpa only [zero_smul, add_zero] using hi
  have hj' : exponential w p (t • (v + (0 : ℝ) • (I * v))) ∈ (A.chart j).source := by
    simpa only [zero_smul, add_zero] using hj
  have hT : variationTimeDerivative Zj (t, 0) = d * variationTimeDerivative Zi (t, 0) :=
    normal_variation_totalDerivative_transition w h hv' hi' hj' (1, 0)
  have hJ : variationTransverseDerivative Zj (t, 0) = d * variationTransverseDerivative Zi (t, 0) :=
    normal_variation_totalDerivative_transition w h hv' hi' hj' (0, 1)
  have hSpeed := original_variation_squared_speed w hComplete hw h j hv' hj'
  change w.weight j (Zj (t, 0)) * ‖variationTimeDerivative Zj (t, 0)‖ ^ 2 =
    pointWeight w p * ‖v + (0 : ℝ) • (I * v)‖ ^ 2 at hSpeed
  simp only [zero_smul, add_zero, hUnit] at hSpeed
  have hd : d ≠ 0 := by
    intro hD
    simp [hT, hD] at hSpeed
  change (variationTransverseDerivative Zj (t, 0) / (I * variationTimeDerivative Zj (t, 0))).re =
    (variationTransverseDerivative Zi (t, 0) / (I * variationTimeDerivative Zi (t, 0))).re
  rw [hJ, hT, ← mul_assoc, mul_comm I d, mul_assoc, mul_div_mul_left _ _ hd]

/-- The actual angular Jacobi coefficient can be computed in any original
chart of its endpoint. -/
theorem originalNormalAngularCoefficient_eq_in_chart
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ)
    {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • v) ∈ (A.chart i).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    originalNormalAngularCoefficient w p v t = normalAngularCoefficientInChart w p v i t :=
  coeff_eq_in_chart_of_has_two_charts w hComplete hw h hv hi (chartIndex_mem A _) hUnit

private theorem originalNormalAngularCoefficient_eventuallyEq_in_chart
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ)
    {v : ℂ} {t : ℝ} (hv : t • v ∈ (tangentBall w p r : Set ℂ))
    (hi : exponential w p (t • v) ∈ (A.chart i).source)
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    originalNormalAngularCoefficient w p v =ᶠ[𝓝 t] normalAngularCoefficientInChart w p v i := by
  let u := I * v
  have hNear : ContinuousAt (fun a : ℝ ↦ (a, (0 : ℝ))) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hv' : t • (v + (0 : ℝ) • u) ∈ (tangentBall w p r : Set ℂ) := by
    simpa only [zero_smul, add_zero] using hv
  have hi' : exponential w p (t • (v + (0 : ℝ) • u)) ∈ (A.chart i).source := by
    simpa only [zero_smul, add_zero] using hi
  filter_upwards [hNear.tendsto.eventually (eventually_original_variation_mem w h i hv' hi')]
    with a ha
  have ha' : a • (v + (0 : ℝ) • u) ∈ (tangentBall w p r : Set ℂ) ∧
      exponential w p (a • (v + (0 : ℝ) • u)) ∈ (A.chart i).source := ha
  simp only [zero_smul, add_zero] at ha'
  exact originalNormalAngularCoefficient_eq_in_chart w hComplete hw h i ha'.1 ha'.2 hUnit

/-- The actual angular coefficient solves the global scalar Jacobi equation
along a unit-speed geodesic as long as it stays in the original normal ball. -/
theorem hasDerivAt_original_normal_angular_jacobi
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) {v : ℂ} {t : ℝ}
    (hv : t • v ∈ (tangentBall w p r : Set ℂ)) (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    let b := originalNormalAngularCoefficient w p v
    HasDerivAt b (deriv b t) t ∧
    HasDerivAt (deriv b) (-gaussianCurvature w (exponential w p (t • v)) * b t) t := by
  intro b
  let i := chartIndex A (exponential w p (t • v))
  let b₀ := normalAngularCoefficientInChart w p v i
  have hi : exponential w p (t • v) ∈ (A.chart i).source := chartIndex_mem A _
  have he : b =ᶠ[𝓝 t] b₀ :=
    originalNormalAngularCoefficient_eventuallyEq_in_chart w hComplete hw h i hv hi hUnit
  have hB : DifferentiableAt ℝ b₀ t :=
    (contDiffAt_original_chart_angular_coefficient w hComplete hw h i hv hi hUnit).differentiableAt
      (by simp)
  have hB' : HasDerivAt (deriv b₀)
      (-gaussianCurvature w (exponential w p (t • v)) * b₀ t) t :=
    hasDerivAt_original_chart_angular_jacobi w hComplete hw h i hv hi hUnit
  rw [he.deriv_eq, he.self_of_nhds]
  exact ⟨hB.hasDerivAt.congr_of_eventuallyEq he, hB'.congr_of_eventuallyEq he.deriv⟩

/-- Global chart choice gives the same unit-normalized initial conditions. -/
theorem original_normal_angular_jacobi_initial
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) {v : ℂ}
    (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1) :
    let b := originalNormalAngularCoefficient w p v
    b 0 = 0 ∧ HasDerivAt b 1 0 := by
  intro b
  have hV : v ≠ 0 := by intro h; simp [h] at hUnit
  have hBall : (0 : ℝ) • v ∈ (tangentBall w p r : Set ℂ) := by
    rw [mem_tangentBall_iff_physical_norm, zero_smul, norm_zero, mul_zero]
    exact h.1
  have hi : exponential w p ((0 : ℝ) • v) ∈ (A.chart (chartIndex A p)).source := by
    rw [zero_smul, original_exponential_zero w hComplete]
    exact chartIndex_mem A p
  have he : b =ᶠ[𝓝 (0 : ℝ)] normalAngularCoefficientInChart w p v (chartIndex A p) :=
    originalNormalAngularCoefficient_eventuallyEq_in_chart w hComplete hw h _ hBall hi hUnit
  obtain ⟨h0, h1⟩ := original_chart_angular_jacobi_initial w hComplete h hV
  exact ⟨he.self_of_nhds.trans h0, h1.congr_of_eventuallyEq he⟩

/-- A unit original radial geodesic in an original normal ball has angular
Jacobi coefficient uniformly comparable to the actual radial distance. -/
theorem original_normal_angular_jacobi_comparison
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r R K : ℝ} (h : IsSmoothExponentialRadius w p r)
    (hR : 0 ≤ R) (hRr : R < r) (hK : 0 ≤ K) (hSmall : K * R ^ 2 ≤ 1 / 4)
    (hCurvature : ∀ i z, z ∈ (A.chart i).target → |localCurvature w i z| ≤ K)
    {v : ℂ} (hUnit : pointWeight w p * ‖v‖ ^ 2 = 1)
    {t : ℝ} (ht : t ∈ Icc 0 R) :
    let b := originalNormalAngularCoefficient w p v
    (1 / 2 ≤ deriv b t ∧ deriv b t ≤ 3 / 2) ∧ (t / 2 ≤ b t ∧ b t ≤ 3 / 2 * t) := by
  intro b
  have hNorm : Real.sqrt (pointWeight w p) * ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) zero_le_one).mp
    simpa only [mul_pow, Real.sq_sqrt (pointWeight_pos w p).le, one_pow] using hUnit
  have hInside (a : ℝ) (ha : a ∈ Icc 0 R) : a • v ∈ (tangentBall w p r : Set ℂ) := by
    rw [mem_tangentBall_iff_physical_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    calc
      Real.sqrt (pointWeight w p) * (a * ‖v‖) =
        a * (Real.sqrt (pointWeight w p) * ‖v‖) := by ring
      _ < r := by rw [hNorm, mul_one]; exact ha.2.trans_lt hRr
  let κ (a : ℝ) := gaussianCurvature w (exponential w p (a • v))
  have hB (a : ℝ) (ha : a ∈ Icc 0 R) :
      HasDerivAt b (deriv b a) a ∧ HasDerivAt (deriv b) (-κ a * b a) a :=
    hasDerivAt_original_normal_angular_jacobi w hComplete hw h (hInside a ha) hUnit
  have hCy (a : ℝ) : |κ a| ≤ K :=
    hCurvature _ _ ((A.chart _).map_source (chartIndex_mem A _))
  obtain ⟨hZero, hOne⟩ := original_normal_angular_jacobi_initial w hComplete hw h hUnit
  exact scalar_jacobi_smallInterval hR hK hSmall (fun a ha ↦ (hB a ha).1) (fun a ha ↦ (hB a ha).2)
    (fun a _ ↦ hCy a) hZero hOne.deriv ht

end WP.V5.Geometry.ConformalNormal.MetricConstruction
