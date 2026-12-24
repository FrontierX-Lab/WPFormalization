import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalExponentialComparison
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.GradientPair
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The original physical energy controls the pullback in the actual normal
chart, including its smooth extension to the whole plane. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function Metric Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Spectral.NetLowCount

open WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry

private theorem covector_norm_sq_apply_le (D : ℂ →L[ℝ] ℝ) (v : ℂ) :
    ‖D v‖ ^ 2 ≤ ((D 1) ^ 2 + (D I) ^ 2) * ‖v‖ ^ 2 := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  have hDv : D v = v.re * D 1 + v.im * D I := by
    nth_rw 1 [hv]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [Real.norm_eq_abs, sq_abs, hDv, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith only [sq_nonneg (v.re * D I - v.im * D 1)]

private theorem normal_pullback_diff_in_chart
    (X : ProperPointedMeasured) (G : SmoothRealization X) (p : X)
    {f : X → ℝ} (hf : IsSmoothRealFunction X G.toConformalRealization f)
    {r : ℝ} (h : letI := G.charts; IsNormalRadius G.weight p r)
    {x : ℂ} (hx : letI := G.charts; x ∈ (tangentBall G.weight p r : Set ℂ))
    (i : ℕ) (hi : letI := G.charts; exponential G.weight p x ∈ (G.atlas.chart i).source) :
    letI := G.charts
    let F := (G.atlas.chart i) ∘ exponential G.weight p
    ContDiffAt ℝ ∞ (f ∘ exponential G.weight p) x ∧
    fderiv ℝ (f ∘ exponential G.weight p) x =
      (fderiv ℝ (f ∘ (G.atlas.chart i).symm) (F x)).comp (fderiv ℝ F x) := by
  let _ := G.charts
  let _ := G.analytic
  intro F
  let e := G.atlas.chart i
  let E := exponential G.weight p
  have hNear := (((contMDiffOn_original_exponential G.weight h).continuousOn.continuousAt
    ((tangentBall G.weight p r).isOpen.mem_nhds hx))).eventually_mem (e.open_source.mem_nhds hi)
  have hEq : f ∘ E =ᶠ[𝓝 x] (f ∘ e.symm) ∘ F := by
    filter_upwards [hNear] with y hy
    change f (E y) = f (e.symm (e (E y)))
    rw [e.left_inv hy]
  have hF : ContDiffAt ℝ ∞ F x := contDiffAt_original_exponential_chart G.weight h i hx hi
  have hϕ : ContDiffAt ℝ ∞ (f ∘ e.symm) (F x) :=
    ((hf.2 i) (F x) (e.map_source hi)).contDiffAt (e.open_target.mem_nhds (e.map_source hi))
  refine ⟨(hϕ.comp x hF).congr_of_eventuallyEq hEq, ?_⟩
  rw [hEq.fderiv_eq,
    fderiv_comp x (hϕ.differentiableAt (by simp)) (hF.differentiableAt (by simp))]

/-- Smooth test functions remain smooth in the actual original normal coordinates. -/
theorem original_normal_pullback_contDiffOn
    (X : ProperPointedMeasured) (G : SmoothRealization X) (p : X)
    {f : X → ℝ} (hf : IsSmoothRealFunction X G.toConformalRealization f)
    {r : ℝ} (h : letI := G.charts; IsNormalRadius G.weight p r) :
    letI := G.charts
    ContDiffOn ℝ ∞ (f ∘ exponential G.weight p) (tangentBall G.weight p r) := by
  let _ := G.charts
  intro x hx
  have hF := normal_pullback_diff_in_chart X G p hf h hx _ (chartIndex_mem G.atlas _)
  exact hF.1.contDiffWithinAt

/-- The differential of the genuine normal pullback, including at the basepoint,
has squared norm bounded by the original physical energy. -/
theorem original_normal_pullback_energy_le
    (X : ProperPointedMeasured) (G : SmoothRealization X) (p : X)
    {f : X → ℝ} (hf : IsSmoothRealFunction X G.toConformalRealization f)
    {r R K : ℝ} (h : letI := G.charts; IsNormalRadius G.weight p r)
    (hR : 0 ≤ R) (hRr : R < r) (hK : 0 ≤ K) (hSmall : K * R ^ 2 ≤ 1 / 4)
    (hCurvature : ∀ i z, letI := G.charts
      z ∈ (G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K)
    {x : ℂ} (hx : letI := G.charts; Real.sqrt (pointWeight G.weight p) * ‖x‖ ≤ R) :
    letI := G.charts
    ‖fderiv ℝ (f ∘ exponential G.weight p) x‖ ^ 2 ≤
      (9 / 4 * pointWeight G.weight p) *
        gradientPairDensity X G.toConformalRealization f f (exponential G.weight p x) := by
  let _ := G.charts
  let _ := G.analytic
  let w := G.weight
  let E := exponential w p
  let i := chartIndex G.atlas (E x)
  let e := G.atlas.chart i
  let F := e ∘ E
  let D := fderiv ℝ (f ∘ e.symm) (F x)
  let L := fderiv ℝ F x
  let m := pointWeight w p
  let n := w.weight i (F x)
  let g := gradientPairDensity X G.toConformalRealization f f (E x)
  have hU : x ∈ (tangentBall w p r : Set ℂ) :=
    (mem_tangentBall_iff_physical_norm w p r x).mpr (hx.trans_lt hRr)
  have hi : E x ∈ e.source := chartIndex_mem G.atlas _
  have hm : 0 < m := pointWeight_pos w p
  have hn : 0 < n := w.positive i _ (e.map_source hi)
  have hg : 0 ≤ g := gradientPairDensity_self_nonneg X G.toConformalRealization f _
  have hDeriv : fderiv ℝ (f ∘ E) x = D.comp L :=
    (normal_pullback_diff_in_chart X G p hf h hU i hi).2
  have hGD : g = ((D 1) ^ 2 + (D I) ^ 2) / n := by
    have hG := WP.V5.Spectral.NormalWeakH1.gradientPairDensity_in_chart X
      G.toConformalRealization hf hf i hi
    change g = (D 1 * D 1 + D I * D I) / n at hG
    simpa only [pow_two] using hG
  have hBound (u : ℂ) : n * ‖L u‖ ^ 2 ≤ 9 / 4 * m * ‖u‖ ^ 2 := by
    by_cases hx0 : x = 0
    · have hE0 : E x = p := by
        rw [hx0]
        exact original_exponential_zero w G.complete_geodesics p
      have hi0 : i = chartIndex G.atlas p := by
        change chartIndex G.atlas (E x) = chartIndex G.atlas p
        rw [hE0]
      have hn0 : n = m := by
        change w.weight i ((G.atlas.chart i) (E x)) = m
        rw [hi0, hE0]
        rfl
      have hId : L = ContinuousLinearMap.id ℝ ℂ := by
        change fderiv ℝ ((G.atlas.chart i) ∘ E) x = _
        rw [hi0, hx0]
        exact fderiv_original_exponential_zero w G.complete_geodesics h
      rw [hn0, hId, ContinuousLinearMap.id_apply]
      nlinarith only [mul_nonneg hm.le (sq_nonneg ‖u‖)]
    · exact (original_exponential_area_and_energy_comparison w G.complete_geodesics G.smooth h
        hR hRr hK hSmall hCurvature i hx0 hx hi).2 u |>.2
  have hGmul : (D 1) ^ 2 + (D I) ^ 2 = n * g := by
    rw [hGD]
    field_simp [hn.ne']
  let C := (9 / 4 * m) * g
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hNorm : ‖D.comp L‖ ≤ Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [ContinuousLinearMap.comp_apply, mul_pow, Real.sq_sqrt hC]
    calc
      ‖D (L u)‖ ^ 2 ≤ ((D 1) ^ 2 + (D I) ^ 2) * ‖L u‖ ^ 2 :=
        covector_norm_sq_apply_le D (L u)
      _ = g * (n * ‖L u‖ ^ 2) := by rw [hGmul]; ring
      _ ≤ g * (9 / 4 * m * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left (hBound u) hg
      _ = C * ‖u‖ ^ 2 := by dsimp [C]; ring
  rw [hDeriv]
  have hh := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hNorm
  rw [Real.sq_sqrt hC] at hh
  exact hh

/-- Extend a smooth original normal pullback to a globally C¹ real function,
preserving its value and derivative germ on the smaller disk. -/
theorem exists_original_normal_pullback_extension
    (X : ProperPointedMeasured) (G : SmoothRealization X) (p : X)
    {f : X → ℝ} (hf : IsSmoothRealFunction X G.toConformalRealization f)
    {r a : ℝ} (h : letI := G.charts; IsNormalRadius G.weight p r)
    (ha : 0 < a) (har : a < r) :
    letI := G.charts
    ∃ F : ℂ → ℝ, ContDiff ℝ 1 F ∧ ∀ x ∈ (tangentBall G.weight p a : Set ℂ),
      F =ᶠ[𝓝 x] f ∘ exponential G.weight p := by
  let _ := G.charts
  let w := G.weight
  let E := exponential w p
  let U : Set ℂ := tangentBall w p r
  let a₀ := a / Real.sqrt (pointWeight w p)
  let r₀ := r / Real.sqrt (pointWeight w p)
  have hRoot : 0 < Real.sqrt (pointWeight w p) := Real.sqrt_pos.mpr (pointWeight_pos w p)
  have ha₀ : 0 < a₀ := div_pos ha hRoot
  have hlt : a₀ < r₀ := div_lt_div_of_pos_right har hRoot
  let k : ContDiffBump (0 : ℂ) := ⟨a₀, (a₀ + r₀) / 2, ha₀, by linarith⟩
  let F : ℂ → ℝ := k * (f ∘ E)
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hOn := original_normal_pullback_contDiffOn X G p hf h
      have hAt := ((hOn x hx).contDiffAt ((tangentBall w p r).isOpen.mem_nhds hx)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ from by simp)
      exact k.contDiff.contDiffAt.mul hAt
    · have hNot : x ∉ tsupport k := by
        rw [k.tsupport_eq]
        have hk : (a₀ + r₀) / 2 < r₀ := by linarith
        exact fun hxK ↦ hx (closedBall_subset_ball hk hxK)
      have hZero : (k : ℂ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
      exact contDiffAt_const.congr_of_eventuallyEq (hZero.mono fun q hq ↦
        show k q * (f (E q)) = 0 by rw [hq, Pi.zero_apply, zero_mul])
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  have hOne : (k : ℂ → ℝ) =ᶠ[𝓝 x] 1 := k.eventuallyEq_one_of_mem_ball hx
  exact hOne.mono fun q hq ↦ show k q * f (E q) = f (E q) by rw [hq, Pi.one_apply, one_mul]

end WP.V5.Spectral.NetLowCount
