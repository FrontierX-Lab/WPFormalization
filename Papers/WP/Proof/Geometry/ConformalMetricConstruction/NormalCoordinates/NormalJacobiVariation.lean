import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalGaussLemma
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalJacobiAlgebra

/-! Linearization of the original normal geodesic family in an original chart. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

theorem contDiffAt_original_halfLogWeight (hw : SmoothWeight M w) (i : ℕ) {z : ℂ}
    (hz : z ∈ (A.chart i).target) :
    ContDiffAt ℝ ∞ (halfLogWeight w i) z := by
  have hW := (hw i z hz).contDiffAt ((A.chart i).open_target.mem_nhds hz)
  exact (hW.log (w.positive i z hz).ne').div_const 2

theorem contDiffAt_variationTimeDerivative {Z : ℝ × ℝ → ℂ} {x : ℝ × ℝ}
    (hZ : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (variationTimeDerivative Z) x :=
  (hZ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_variationTransverseDerivative {Z : ℝ × ℝ → ℂ} {x : ℝ × ℝ}
    (hZ : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (variationTransverseDerivative Z) x :=
  (hZ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- In the smooth normal family the time derivative of the transverse field
is the transverse derivative of the time velocity. -/
theorem hasDerivAt_variation_transverse_time {Z : ℝ × ℝ → ℂ} {t s : ℝ}
    (hZ : ContDiffAt ℝ ∞ Z (t, s)) :
    HasDerivAt (fun a ↦ variationTransverseDerivative Z (a, s))
      (variationTransverseDerivative (variationTimeDerivative Z) (t, s)) t := by
  obtain ⟨d, hDt, hDs⟩ := hasDerivAt_variation_mixed hZ
  have hDs' := hasDerivAt_variationTransverse
    ((contDiffAt_variationTimeDerivative hZ).differentiableAt (by simp))
  rw [← hDs.unique hDs']
  exact hDt

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

set_option maxHeartbeats 1200000 in
-- Successive chain rules compute the same slopes in two different coordinate slices.
/-- The genuine transverse variation of an original radial geodesic satisfies
the linearization of its exact original conformal geodesic acceleration. -/
theorem hasDerivAt_original_variation_jacobi
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ) {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • (v + s • u)) ∈ (A.chart i).source) :
    let Z := originalNormalVariation w p v u i
    let V := variationTimeDerivative Z
    let J := variationTransverseDerivative Z
    let J₁ := variationTransverseDerivative V
    let C (q : ℂ) := complexCoefficient (fderiv ℝ (halfLogWeight w i) q)
    HasDerivAt (fun a ↦ J₁ (a, s))
      (-(2 * V (t, s) * J₁ (t, s) * C (Z (t, s))) -
        V (t, s) ^ 2 * fderiv ℝ C (Z (t, s)) (J (t, s))) t := by
  intro Z V J J₁ C
  have hZ : ContDiffAt ℝ ∞ Z (t, s) :=
    contDiffAt_original_exponential_variation w h i hv hp
  have hV : ContDiffAt ℝ ∞ V (t, s) := contDiffAt_variationTimeDerivative hZ
  obtain ⟨d, hT, hS⟩ := hasDerivAt_variation_mixed hV
  have hLine : ContinuousAt (fun a : ℝ ↦ (t, a)) s :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hODE : (fun a ↦ variationTimeDerivative V (t, a)) =ᶠ[𝓝 s]
      (fun a ↦ geodesicAcceleration w i (Z (t, a)) (V (t, a))) := by
    filter_upwards [hLine.tendsto.eventually (eventually_original_variation_mem w h i hv hp)]
      with a ha
    have hD : ContDiffAt ℝ ∞ Z (t, a) :=
      contDiffAt_original_exponential_variation w h i ha.1 ha.2
    have hDV := hasDerivAt_variationTime
      ((contDiffAt_variationTimeDerivative hD).differentiableAt (by simp))
    exact hDV.unique (hasDerivAt_original_variation_timeDerivative w hComplete h i ha.1 ha.2)
  have hJS : HasDerivAt (fun a ↦ Z (t, a)) (J (t, s)) s :=
    hasDerivAt_variationTransverse (hZ.differentiableAt (by simp))
  have hVS : HasDerivAt (fun a ↦ V (t, a)) (J₁ (t, s)) s :=
    hasDerivAt_variationTransverse (hV.differentiableAt (by simp))
  have hC : DifferentiableAt ℝ C (Z (t, s)) := by
    have hΦ := contDiffAt_original_halfLogWeight w hw i ((A.chart i).map_source hp)
    exact (contDiffAt_complexCoefficient_fderiv hΦ).differentiableAt (by simp)
  have hCS : HasDerivAt (fun a ↦ C (Z (t, a))) (fderiv ℝ C (Z (t, s)) (J (t, s))) s :=
    by
      change HasDerivAt (C ∘ (fun a ↦ Z (t, a))) (fderiv ℝ C (Z (t, s)) (J (t, s))) s
      exact hC.hasFDerivAt.comp_hasDerivAt s hJS
  have hVSQ := (hVS.fun_pow 2).neg
  have hDif := hVSQ.fun_mul hCS
  have hDif' : HasDerivAt (fun a ↦ geodesicAcceleration w i (Z (t, a)) (V (t, a)))
      (-(2 * V (t, s) * J₁ (t, s) * C (Z (t, s))) -
        V (t, s) ^ 2 * fderiv ℝ C (Z (t, s)) (J (t, s))) s := by
    simp_rw [geodesicAcceleration_eq_complexCoefficient]
    change HasDerivAt (fun a ↦ -(V (t, a) ^ 2) * C (Z (t, a))) _ s
    convert hDif using 1
    simp only [Pi.neg_apply]
    ring
  have hEq := (hS.congr_of_eventuallyEq hODE.symm).unique hDif'
  change HasDerivAt (fun a ↦ J₁ (a, s)) d t at hT
  rwa [hEq] at hT

end WP.V5.Geometry.ConformalNormal.MetricConstruction
