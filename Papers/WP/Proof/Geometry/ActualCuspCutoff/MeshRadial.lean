import Papers.WP.Proof.Local.JointCuspPresmoothing
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshJacobi
/-! Two-sided version of the radial variation in JointCuspPresmoothing. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs.Mesh
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

open private normalFrame_weighted_norm_sq
  from Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalFrameComparison

set_option maxHeartbeats 1200000 in
-- Polar differentiation involves both the actual and the normalized chart vectors.
theorem radial_estimate {o : X} {K r ε : ℝ} (hK : 0 < K)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hκ : letI := g.charts; ∀ p : X, |gaussianCurvature g.weight p| ≤ K)
    (h : letI := g.charts; IsNormalRadius g.weight o r) (i : ℕ) (x u : ℂ)
    (hx : letI := g.charts; x ∈ (tangentBall g.weight o r : Set ℂ))
    (hsmall : letI := g.charts; K * (Real.sqrt (pointWeight g.weight o) * ‖x‖) ^ 2
      ≤ ε / 32)
    (hi : letI := g.charts; exponential g.weight o x ∈ (g.atlas.chart i).source) :
    letI := g.charts
    let F := (g.atlas.chart i) ∘ exponential g.weight o
    let G := g.weight.weight i (F x) * ‖fderiv ℝ F x u‖ ^ 2
    ∃ d : ℝ, |d - 2 * G| ≤ ε * G ∧ HasDerivAt (fun s : ℝ => g.weight.weight i (F (s • x)) *
      ‖fderiv ℝ F (s • x) (s • u)‖ ^ 2) d 1 := by
  let _ := g.charts
  let _ := g.analytic
  intro F G
  let w := g.weight
  let E := exponential w o
  let e := g.atlas.chart i
  by_cases hx₀ : x = 0
  · subst x
    let C := w.weight i (F 0) * ‖fderiv ℝ F 0 u‖ ^ 2
    have hc : 0 ≤ C := mul_nonneg (w.positive i _ (e.map_source hi)).le (sq_nonneg _)
    have hd := ((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const C
    refine ⟨_, ?_, hd.congr_of_eventuallyEq ?_⟩
    · change |2 * 1 ^ (2 - 1 : ℕ) * 1 * C - 2 * C| ≤ ε * C
      simpa using mul_nonneg he.le hc
    filter_upwards with s
    simp only [smul_zero, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, C, w,
      Pi.pow_apply]
    ring
  let m := pointWeight w o
  have hm : 0 < m := pointWeight_pos w o
  let t := Real.sqrt m * ‖x‖
  have ht : 0 < t := mul_pos (Real.sqrt_pos.mpr hm) (norm_pos_iff.mpr hx₀)
  let v := t⁻¹ • x
  have hEq : t • v = x := by simp only [v, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hS : t ^ 2 = m * ‖x‖ ^ 2 := by unfold t; rw [mul_pow, Real.sq_sqrt hm.le]
  have hUnit : m * ‖v‖ ^ 2 = 1 := by
    rw [show v = t⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le), mul_pow, mul_left_comm, ← hS, ← mul_pow,
      inv_mul_cancel₀ ht.ne', one_pow]
  have hv : v ≠ 0 := fun he => hx₀ (by rw [← hEq, he, smul_zero])
  have hvn : Real.sqrt m * ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt hm.le, hUnit, one_pow]
  let b := originalNormalAngularCoefficient w o v
  let κ (s : ℝ) := gaussianCurvature w (E (s • v))
  have hr : t < r := (mem_tangentBall_iff_physical_norm w o r x).mp hx
  have hs := IsNormalRadius.smoothExponentialRadius w h
  have hB (s : ℝ) (hs' : s ∈ Icc 0 t) :
      HasDerivAt b (deriv b s) s ∧ HasDerivAt (deriv b) (-κ s * b s) s := by
    have hv' : s • v ∈ (tangentBall w o r : Set ℂ) := by
      rw [mem_tangentBall_iff_physical_norm, norm_smul, Real.norm_of_nonneg hs'.1,
        mul_left_comm, hvn, mul_one]
      exact hs'.2.trans_lt hr
    exact hasDerivAt_original_normal_angular_jacobi w g.complete_geodesics g.smooth hs hv' hUnit
  obtain ⟨hb₀, hb₁⟩ := original_normal_angular_jacobi_initial w g.complete_geodesics
    g.smooth hs hUnit
  have hp := jacobi_relative ht hK he he' hsmall hB (fun a _ => hκ _) hb₀ hb₁.deriv
  have htn : HasDerivAt (fun s : ℝ => s * t) t 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const t
  have hb' : HasDerivAt b (deriv b t) (1 * t) := by
    rw [one_mul]
    exact (hB t ⟨ht.le, le_rfl⟩).1
  let C := (u / v).re ^ 2
  let D := (u / v).im ^ 2 / t ^ 2
  have hc : 0 ≤ C := sq_nonneg _
  have hd : 0 ≤ D := by unfold D; positivity
  have hex := (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const C).add
    (((hb'.comp (1 : ℝ) htn).pow 2).mul_const D)
  have heq : (fun s : ℝ => w.weight i (F (s • x)) *
      ‖fderiv ℝ F (s • x) (s • u)‖ ^ 2) =ᶠ[𝓝 1]
      fun s => s ^ 2 * C + b (s * t) ^ 2 * D := by
    have hn : ∀ᶠ s in 𝓝 (1 : ℝ), s • x ∈ (tangentBall w o r : Set ℂ) ∧
        E (s • x) ∈ e.source := by
      have he' : ContinuousAt E x :=
        ((contMDiffOn_original_exponential w h).continuousOn x hx).continuousAt
        ((tangentBall w o r).isOpen.mem_nhds hx)
      have ht' : Tendsto (fun s : ℝ => s • x) (𝓝 1) (𝓝 x) := by
        have h : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
        simpa only [one_smul] using h.tendsto (1 : ℝ)
      exact (ht'.eventually_mem ((tangentBall w o r).isOpen.mem_nhds hx)).and
        ((he'.tendsto.comp ht').eventually_mem (e.open_source.mem_nhds hi))
    filter_upwards [hn, Ioi_mem_nhds zero_lt_one] with s hsx hsp
    change 0 < s at hsp
    have hq : (s * t) • v = s • x := by rw [mul_smul, hEq]
    obtain ⟨V, hV, hJ, hSpeed⟩ := exists_original_exponential_radial_angular_frame
      w g.complete_geodesics g.smooth hs i hUnit (mul_pos hsp ht)
      (by rw [hq]; exact hsx.1) (by rw [hq]; exact hsx.2)
    have hnorm := normalFrame_weighted_norm_sq hv hV hJ hSpeed u
    rw [hq, hUnit] at hnorm
    change w.weight i (F (s • x)) * ‖fderiv ℝ F (s • x) (s • u)‖ ^ 2 =
      s ^ 2 * C + b (s * t) ^ 2 * D
    rw [map_smul, norm_smul, Real.norm_of_nonneg hsp.le, mul_pow, mul_left_comm, hnorm]
    unfold C D b
    field_simp
  have hg : G = C + b t ^ 2 * D := by
    simpa only [one_smul, one_pow, one_mul] using heq.self_of_nhds
  refine ⟨2 * C + 2 * b t * (deriv b t * t) * D, ?_, ?_⟩
  · rw [hg]
    exact radial_error hc hd he.le hp.1 hp.2
  · apply HasDerivAt.congr_of_eventuallyEq _ heq
    simpa [Function.comp_def] using! hex

end WP.V5.Spectral.PlanarCutoffs.Mesh
