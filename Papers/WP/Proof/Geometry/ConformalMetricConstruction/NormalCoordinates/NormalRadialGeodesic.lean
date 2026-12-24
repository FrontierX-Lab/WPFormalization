import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicCovectors
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicEnergy
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveSpeed
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Elementary

/-! The original exponential restricted to radial rays and the associated physical speed. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology Manifold

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem derivative_comp_mul {F : ℝ → ℂ} {t c : ℝ}
    (h : DifferentiableAt ℝ F (c * t)) :
    fderiv ℝ (fun s : ℝ ↦ F (c * s)) t 1 = c • fderiv ℝ F (c * t) 1 := by
  have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hComp := h.hasFDerivAt.comp t hmul.hasFDerivAt
  change fderiv ℝ (F ∘ fun s : ℝ ↦ c * s) t 1 = _
  rw [hComp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (c * t) ((1 : ℝ) • c) = _
  rw [one_smul]
  simp

private theorem geodesicAcceleration_smul (i : ℕ) (z v : ℂ) (c : ℝ) :
    geodesicAcceleration w i z (c • v) = (c ^ 2) • geodesicAcceleration w i z v := by
  rw [geodesicAcceleration_eq_complexCoefficient, geodesicAcceleration_eq_complexCoefficient]
  simp only [Complex.real_smul, Complex.ofReal_pow, mul_pow]
  ring

/-- Time rescaling of a solution keeps the exact original geodesic equation. -/
theorem isGeodesicCurve_rescale {γ : ℝ → M} (hγ : IsGeodesicCurve w γ) (c : ℝ) :
    IsGeodesicCurve w (fun t ↦ γ (c * t)) := by
  have hφ : ContDiff ℝ ∞ (fun t : ℝ ↦ c * t) := contDiff_const.mul contDiff_id
  refine ⟨hγ.1.comp hφ.continuous, fun i ↦ ⟨?_, ?_⟩⟩
  · exact ((hγ.2 i).1).comp hφ.contDiffOn (fun _ ht ↦ ht)
  · intro t ht
    let e := A.chart i
    let F := e ∘ γ
    let V (s : ℝ) := fderiv ℝ F s 1
    have hOpen : IsOpen (γ ⁻¹' e.source) := e.open_source.preimage hγ.1
    have ht₀ : c * t ∈ γ ⁻¹' e.source := ht
    have hF : ContDiffAt ℝ ∞ F (c * t) :=
      ((hγ.2 i).1 (c * t) ht₀).contDiffAt (hOpen.mem_nhds ht₀)
    have hV : DifferentiableAt ℝ V (c * t) :=
      ((hF.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hNear : ∀ᶠ s in 𝓝 t, c * s ∈ γ ⁻¹' e.source :=
      hφ.continuous.continuousAt.eventually_mem (hOpen.mem_nhds ht₀)
    have hEq : (fun s ↦ fderiv ℝ (fun r ↦ F (c * r)) s 1) =ᶠ[𝓝 t]
        (fun s ↦ c • V (c * s)) := by
      filter_upwards [hNear] with s hs
      exact derivative_comp_mul
        ((((hγ.2 i).1 (c * s) hs).contDiffAt (hOpen.mem_nhds hs)).differentiableAt (by simp))
    have hDiff : DifferentiableAt ℝ (fun s ↦ V (c * s)) t :=
      hV.comp t (hφ.differentiable (by simp) t)
    change fderiv ℝ (fun s ↦ fderiv ℝ (fun r ↦ F (c * r)) s 1) t 1 =
      geodesicAcceleration w i (F (c * t)) (fderiv ℝ (fun r ↦ F (c * r)) t 1)
    rw [hEq.fderiv_eq, fderiv_fun_const_smul hDiff, smul_apply,
      derivative_comp_mul hV, smul_smul, ← pow_two,
      derivative_comp_mul (hF.differentiableAt (by simp)),
      geodesicAcceleration_smul, (hγ.2 i).2 (c * t) ht]
    rfl

theorem initialGeodesic_rescale {p : M} {v : ℂ} {γ : ℝ → M}
    (hγ : InitialGeodesic w p v γ) (c : ℝ) :
    InitialGeodesic w p (c • v) (fun t ↦ γ (c * t)) := by
  refine ⟨isGeodesicCurve_rescale w hγ.1 c, by simpa using hγ.2.1, ?_⟩
  let e := A.chart (chartIndex A p)
  have h0 : γ 0 ∈ e.source := by simpa only [hγ.2.1] using chartIndex_mem A p
  have hSmooth : ContDiffAt ℝ ∞ (e ∘ γ) 0 :=
    ((hγ.1.2 (chartIndex A p)).1 0 h0).contDiffAt ((e.open_source.preimage hγ.1.1).mem_nhds h0)
  have hd : DifferentiableAt ℝ (e ∘ γ) 0 := hSmooth.differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (e ∘ γ) (c * 0) := by simpa using hd
  change fderiv ℝ (fun t ↦ (e ∘ γ) (c * t)) 0 1 = c • v
  rw [derivative_comp_mul hd', mul_zero, hγ.2.2]

/-- The original exponential follows its original geodesic at scaled time. -/
theorem exponential_smul_eq_geodesic {p : M} {v : ℂ} {γ : ℝ → M}
    (hComplete : GeodesicallyComplete w) (hγ : InitialGeodesic w p v γ) (t : ℝ) :
    exponential w p (t • v) = γ t := by
  classical
  have hRescale := initialGeodesic_rescale w hγ t
  have existsRescale : ∃ δ, InitialGeodesic w p (t • v) δ := ⟨_, hRescale⟩
  unfold exponential
  rw [dite_eq_left existsRescale]
  obtain ⟨δ, _, hUnique⟩ := hComplete p (t • v)
  rw [hUnique _ (Classical.choose_spec existsRescale), ← hUnique _ hRescale]
  change γ (t * 1) = γ t
  rw [mul_one]

/-- The normal radius hypothesis supplies a true original exponential chart
strictly larger than the chosen lower bound at every basepoint. -/
theorem exists_original_normal_radius_gt (p : M) {ε : ℝ}
    (h : ENNReal.ofReal ε < globalInjectivityRadius w) :
    ∃ r : ℝ, ε < r ∧ IsNormalRadius w p r := by
  have hp : ENNReal.ofReal ε < injectivityRadius w p := h.trans_le (iInf_le _ p)
  change ENNReal.ofReal ε < sSup {r : ℝ≥0∞ | ∃ t : ℝ,
    r = ENNReal.ofReal t ∧ IsNormalRadius w p t} at hp
  obtain ⟨_, ⟨r, rfl, hr⟩, hlt⟩ := lt_sSup_iff.mp hp
  refine ⟨r, ?_, hr⟩
  exact lt_of_not_ge (fun hle ↦ hlt.not_ge (ENNReal.ofReal_le_ofReal hle))

/-- The original tangent ball uses the actual physical norm of the seed velocity. -/
theorem mem_tangentBall_iff_physical_norm (p : M) (r : ℝ) (v : ℂ) :
    v ∈ (tangentBall w p r : Set ℂ) ↔ Real.sqrt (pointWeight w p) * ‖v‖ < r := by
  change v ∈ ball 0 (r / Real.sqrt (pointWeight w p)) ↔ _
  rw [mem_ball, dist_zero_right, lt_div_iff₀ (Real.sqrt_pos.mpr (pointWeight_pos w p)),
    mul_comm ‖v‖]

private theorem geodesic_isC1Curve {γ : ℝ → M} (hγ : IsGeodesicCurve w γ) : IsC1Curve A γ :=
  ⟨hγ.1, fun i ↦ (hγ.2 i).1.of_le (by simp)⟩

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The physical speed is constant along the original complete geodesic,
using the original conformal weight and literal original chart derivative. -/
theorem original_geodesic_curveSpeed_const {γ : ℝ → M} (hγ : IsGeodesicCurve w γ)
    (hSmooth : SmoothWeight M w) (s t : ℝ) :
    curveSpeed w γ s = curveSpeed w γ t := by
  let hC := geodesic_isC1Curve w hγ
  let E := fun u : ℝ ↦ curveSpeed w γ u ^ 2
  have hDE (u : ℝ) : HasDerivAt E 0 u := by
    let i := chartIndex A (γ u)
    let e := A.chart i
    have hu : γ u ∈ e.source := chartIndex_mem A (γ u)
    have hDer := original_geodesic_energy_derivative_zero w hγ hSmooth i u hu
    apply hDer.congr_of_eventuallyEq
    filter_upwards [(e.open_source.preimage hγ.1).mem_nhds hu] with q hq
    change (curveSpeed w γ q)^2 =
      w.weight i (e (γ q)) * ‖fderiv ℝ (e ∘ γ) q 1‖ ^ 2
    rw [curveSpeed_eq_in_chart w hC hq, coordinateSpeed, mul_pow,
      Real.sq_sqrt (w.positive i _ (e.map_source hq)).le]
  have hEq : E s = E t :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun u _ ↦ (hDE u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ (hDE u).deriv) (mem_univ s) (mem_univ t)
  have hNonneg (u : ℝ) : 0 ≤ curveSpeed w γ u :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (sq_eq_sq₀ (hNonneg s) (hNonneg t)).mp hEq

/-- Initial normalization of the physical speed holds at every time. -/
theorem initialGeodesic_curveSpeed_eq {p : M} {v : ℂ} {γ : ℝ → M}
    (hγ : InitialGeodesic w p v γ) (hw : SmoothWeight M w) (t : ℝ) :
    curveSpeed w γ t = Real.sqrt (pointWeight w p) * ‖v‖ := by
  rw [original_geodesic_curveSpeed_const w hγ.1 hw t 0]
  have hState : curveSpeed w γ 0 = Real.sqrt (pointWeight w p) *
      ‖fderiv ℝ ((A.chart (chartIndex A p)) ∘ γ) 0 1‖ := by
    unfold curveSpeed coordinateSpeed pointWeight
    rw [hγ.2.1]
  rw [hState, hγ.2.2]

/-- An exponential endpoint lies at most its radial physical length from the basepoint. -/
theorem original_intrinsicEDist_exponential_le (hComplete : GeodesicallyComplete w)
    (hw : SmoothWeight M w) (p : M) (v : ℂ) :
    intrinsicEDist w p (exponential w p v) ≤
      ENNReal.ofReal (Real.sqrt (pointWeight w p) * ‖v‖) := by
  obtain ⟨γ, hγ, _⟩ := hComplete p v
  have hγ1 : γ 1 = exponential w p v := by
    simpa only [one_smul] using (exponential_smul_eq_geodesic w hComplete hγ 1).symm
  refine (intrinsicEDist_le_curveLength w (geodesic_isC1Curve w hγ.1) hγ.2.1 hγ1).trans ?_
  unfold curveLength
  simp_rw [initialGeodesic_curveSpeed_eq w hγ hw]
  simp [MeasureTheory.Measure.restrict_apply, Real.volume_Icc]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
