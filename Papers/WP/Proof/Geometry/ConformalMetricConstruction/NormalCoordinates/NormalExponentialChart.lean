import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalRadialGeodesic
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget
import Papers.WP.Proof.Spectral.NormalWeakH1.ChartMeasure

/-! The original normal chart is the actual smooth exponential of the original geodesic equation. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped ContDiff ENNReal Topology Manifold

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The actual exponential is smooth on every original normal velocity ball. -/
theorem contMDiffOn_original_exponential {p : M} {r : ℝ} (h : IsNormalRadius w p r) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (exponential w p) (tangentBall w p r) := by
  obtain ⟨_, W, e, hE⟩ := h
  let U := tangentBall w p r
  have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : U ↦ exponential w p v) := by
    rw [show (fun v : U ↦ exponential w p v) = (Subtype.val : W → M) ∘ e
      from funext fun v ↦ (hE v).symm]
    exact contMDiff_subtype_val.comp e.contMDiff
  intro v hv
  exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨v, hv⟩)).mp he.contMDiffAt).contMDiffWithinAt

/-- A coordinate expression of the original exponential is smooth at every
normal velocity whose endpoint lies in the chosen original chart. -/
theorem contDiffAt_original_exponential_chart [IsManifold 𝓘(ℂ, ℂ) ω M]
    {p : M} {r : ℝ} (h : IsNormalRadius w p r) (i : ℕ) {v : ℂ}
    (hv : v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p v ∈ (A.chart i).source) :
    ContDiffAt ℝ ∞ ((A.chart i) ∘ exponential w p) v := by
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    WP.V5.Spectral.NormalWeakH1.isManifold_real_of_complex_analytic
  have he : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (exponential w p) v :=
    ((contMDiffOn_original_exponential w h) v hv).contMDiffAt
      ((tangentBall w p r).isOpen.mem_nhds hv)
  let e := A.chart i
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (A.mem_atlas i))
  exact contMDiffAt_iff_contDiffAt.mp
    (((hc (exponential w p v) hp).contMDiffAt (e.open_source.mem_nhds hp)).comp v he)

/-- Smoothness of the original exponential on a positive velocity ball,
independent of its injectivity. -/
def IsSmoothExponentialRadius (p : M) (r : ℝ) : Prop :=
  0 < r ∧ ContinuousOn (exponential w p) (tangentBall w p r) ∧
    ∀ i v, v ∈ (tangentBall w p r : Set ℂ) → exponential w p v ∈ (A.chart i).source →
      ContDiffAt ℝ ∞ ((A.chart i) ∘ exponential w p) v

theorem IsNormalRadius.smoothExponentialRadius [IsManifold 𝓘(ℂ, ℂ) ω M]
    {p : M} {r : ℝ} (h : IsNormalRadius w p r) : IsSmoothExponentialRadius w p r :=
  ⟨h.1, (contMDiffOn_original_exponential w h).continuousOn,
    fun i _ hv hp => contDiffAt_original_exponential_chart w h i hv hp⟩

theorem contDiffAt_original_exponential_on_smooth_radius
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ) {v : ℂ}
    (hv : v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p v ∈ (A.chart i).source) :
    ContDiffAt ℝ ∞ ((A.chart i) ∘ exponential w p) v :=
  h.2.2 i v hv hp

private theorem hasDerivAt_radial_line (v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • v) v t := by
  simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v

/-- The geodesic chosen by the original exponential starts at the actual basepoint. -/
theorem original_exponential_zero (hComplete : GeodesicallyComplete w) (p : M) :
    exponential w p 0 = p := by
  obtain ⟨γ, hγ, _⟩ := hComplete p (0 : ℂ)
  simpa only [zero_smul, hγ.2.1] using exponential_smul_eq_geodesic w hComplete hγ 0

/-- The derivative of the original exponential at zero is the identity in
the original selected chart, which is the chart defining its seed. -/
theorem fderiv_original_exponential_zero_of_smooth_radius [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hComplete : GeodesicallyComplete w) {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) :
    fderiv ℝ ((A.chart (chartIndex A p)) ∘ exponential w p) 0 =
      ContinuousLinearMap.id ℝ ℂ := by
  let e := A.chart (chartIndex A p)
  let F := e ∘ exponential w p
  have hv : (0 : ℂ) ∈ (tangentBall w p r : Set ℂ) := by
    rw [mem_tangentBall_iff_physical_norm]
    simpa only [norm_zero, mul_zero] using h.1
  have hp : exponential w p 0 ∈ e.source := by
    rw [original_exponential_zero w hComplete]
    exact chartIndex_mem A p
  have hF : DifferentiableAt ℝ F 0 :=
    (contDiffAt_original_exponential_on_smooth_radius w h _ hv hp).differentiableAt (by simp)
  ext1 v
  obtain ⟨γ, hγ, _⟩ := hComplete p v
  have hF' : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • v) := by
    simpa only [zero_smul] using hF.hasFDerivAt
  have hc := hF'.comp_hasDerivAt 0 (hasDerivAt_radial_line v 0)
  have hEq : (fun t ↦ F (t • v)) =ᶠ[𝓝 (0 : ℝ)] e ∘ γ :=
    Filter.Eventually.of_forall (fun t ↦ congrArg e (exponential_smul_eq_geodesic w hComplete hγ t))
  have hD := (hc.congr_of_eventuallyEq hEq.symm).hasFDerivAt.fderiv
  have hD₁ := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hD
  simpa only [F, e, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ContinuousLinearMap.id_apply, hγ.2.2] using hD₁.symm

/-- The derivative in the radial direction has exactly the original initial
physical norm, for any original endpoint chart. -/
theorem original_exponential_radial_norm_of_smooth_radius [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ) {v : ℂ}
    (hv : v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p v ∈ (A.chart i).source) :
    coordinateSpeed w i ((A.chart i) (exponential w p v))
      (fderiv ℝ ((A.chart i) ∘ exponential w p) v v) =
        Real.sqrt (pointWeight w p) * ‖v‖ := by
  let e := A.chart i
  let F := e ∘ exponential w p
  obtain ⟨γ, hγ, _⟩ := hComplete p v
  have hF : DifferentiableAt ℝ F v :=
    (contDiffAt_original_exponential_on_smooth_radius w h i hv hp).differentiableAt (by simp)
  have hF' : HasFDerivAt F (fderiv ℝ F v) ((1 : ℝ) • v) := by
    simpa only [one_smul] using hF.hasFDerivAt
  have hc := hF'.comp_hasDerivAt 1 (hasDerivAt_radial_line v 1)
  have hEq : (fun t ↦ F (t • v)) =ᶠ[𝓝 (1 : ℝ)] e ∘ γ :=
    Filter.Eventually.of_forall (fun t ↦ congrArg e (exponential_smul_eq_geodesic w hComplete hγ t))
  have hD := (hc.congr_of_eventuallyEq hEq.symm).hasFDerivAt.fderiv
  have hV : fderiv ℝ (e ∘ γ) 1 1 = fderiv ℝ F v v := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hD
  have hC : IsC1Curve A γ := ⟨hγ.1.1, fun k ↦ (hγ.1.2 k).1.of_le (by simp)⟩
  have hg : exponential w p v = γ 1 := by
    simpa only [one_smul] using exponential_smul_eq_geodesic w hComplete hγ 1
  have hγ1 : γ 1 ∈ e.source := hg ▸ hp
  rw [← initialGeodesic_curveSpeed_eq w hγ hw 1, curveSpeed_eq_in_chart w hC hγ1, hg, hV]

theorem fderiv_original_exponential_zero [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hComplete : GeodesicallyComplete w) {p : M} {r : ℝ} (h : IsNormalRadius w p r) :
    fderiv ℝ ((A.chart (chartIndex A p)) ∘ exponential w p) 0 =
      ContinuousLinearMap.id ℝ ℂ :=
  fderiv_original_exponential_zero_of_smooth_radius w hComplete (IsNormalRadius.smoothExponentialRadius w h)

theorem original_exponential_radial_norm [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r : ℝ} (h : IsNormalRadius w p r) (i : ℕ) {v : ℂ}
    (hv : v ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p v ∈ (A.chart i).source) :
    coordinateSpeed w i ((A.chart i) (exponential w p v))
      (fderiv ℝ ((A.chart i) ∘ exponential w p) v v) =
        Real.sqrt (pointWeight w p) * ‖v‖ :=
  original_exponential_radial_norm_of_smooth_radius w hComplete hw
    (IsNormalRadius.smoothExponentialRadius w h) i hv hp

end WP.V5.Geometry.ConformalNormal.MetricConstruction

namespace WP.V5.Geometry.ConformalNormal

open WP.V5.MeasuredGeometry MetricConstruction

/-- A velocity in the original tangent ball maps into the actual metric ball. -/
theorem original_exponential_mem_metric_ball (X : ProperPointedMeasured) (G : SmoothRealization X)
    (p : X) {r : ℝ} {v : ℂ}
    (hv : letI := G.charts; v ∈ (tangentBall G.weight p r : Set ℂ)) :
    letI := G.charts
    exponential G.weight p v ∈ ball p r := by
  let _ := G.charts
  let _ := G.analytic
  have hLen := original_intrinsicEDist_exponential_le G.weight G.complete_geodesics G.smooth p v
  rw [← G.metric_eq] at hLen
  have hLen' := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hLen
  exact mem_ball.mpr ((dist_comm _ _).trans_le hLen' |>.trans_lt
    ((mem_tangentBall_iff_physical_norm G.weight p r v).mp hv))

end WP.V5.Geometry.ConformalNormal
