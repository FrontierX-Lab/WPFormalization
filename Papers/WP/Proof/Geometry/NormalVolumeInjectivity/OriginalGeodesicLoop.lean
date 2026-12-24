import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.TerminalCollision
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalVariationGeodesic
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicUniqueness
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveReparametrization

/-! Turning the opposing original terminal directions at a first collision
into a genuine based geodesic return of the exact original length. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem fderiv_affine_time {F : ℝ → ℂ} {c s t : ℝ}
    (hF : DifferentiableAt ℝ F (c * t + s)) :
    fderiv ℝ (fun a : ℝ ↦ F (c * a + s)) t 1 = c • fderiv ℝ F (c * t + s) 1 := by
  have hA : HasDerivAt (fun a : ℝ ↦ c * a + s) c t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).add_const s
  have hd := hF.hasFDerivAt.comp_hasDerivAt t hA
  change HasDerivAt (fun a : ℝ ↦ F (c * a + s)) (fderiv ℝ F (c * t + s) c) t at hd
  have he := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hd.hasFDerivAt.fderiv
  rw [he, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  simpa only [smul_eq_mul, mul_one] using map_smul (fderiv ℝ F (c * t + s)) c (1 : ℝ)

private theorem fderiv_translate_time {F : ℝ → ℂ} {s t : ℝ}
    (hF : DifferentiableAt ℝ F (t + s)) :
    fderiv ℝ (fun a : ℝ ↦ F (a + s)) t 1 = fderiv ℝ F (t + s) 1 := by
  simpa only [one_mul, one_smul] using fderiv_affine_time (c := 1)
    (show DifferentiableAt ℝ F ((1 : ℝ) * t + s) by simpa only [one_mul] using hF)

theorem isGeodesicCurve_translate {γ : ℝ → M} (hγ : IsGeodesicCurve w γ) (s : ℝ) :
    IsGeodesicCurve w (fun t ↦ γ (t + s)) := by
  let τ (t : ℝ) := t + s
  have hτ : ContDiff ℝ ∞ τ := contDiff_id.add contDiff_const
  refine ⟨hγ.1.comp hτ.continuous, fun i ↦ ⟨?_, ?_⟩⟩
  · exact ((hγ.2 i).1).comp hτ.contDiffOn (fun _ ht ↦ ht)
  · intro t ht
    let e := A.chart i
    let F := e ∘ γ
    let V (q : ℝ) := fderiv ℝ F q 1
    have hOpen : IsOpen (γ ⁻¹' e.source) := e.open_source.preimage hγ.1
    have hSource : t + s ∈ γ ⁻¹' e.source := ht
    have hF : ContDiffAt ℝ ∞ F (t + s) :=
      ((hγ.2 i).1 (t + s) hSource).contDiffAt (hOpen.mem_nhds hSource)
    have hV : DifferentiableAt ℝ V (t + s) :=
      ((hF.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hNear : ∀ᶠ q in 𝓝 t, q + s ∈ γ ⁻¹' e.source :=
      hτ.continuous.continuousAt.eventually_mem (hOpen.mem_nhds hSource)
    have hEq : (fun q ↦ fderiv ℝ (fun a ↦ F (a + s)) q 1) =ᶠ[𝓝 t]
        (fun q ↦ V (q + s)) := by
      filter_upwards [hNear] with q hq
      exact fderiv_translate_time
        ((((hγ.2 i).1 (q + s) hq).contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by simp))
    have hODE : fderiv ℝ V (t + s) 1 = geodesicAcceleration w i (F (t + s)) (V (t + s)) :=
      (hγ.2 i).2 (t + s) hSource
    change fderiv ℝ (fun q ↦ fderiv ℝ (fun a ↦ F (a + s)) q 1) t 1 =
      geodesicAcceleration w i (F (t + s)) (fderiv ℝ (fun a ↦ F (a + s)) t 1)
    rw [hEq.fderiv_eq, fderiv_translate_time hV,
      fderiv_translate_time (hF.differentiableAt (by simp)), hODE]

private theorem original_radial_time_velocity_eq {p : M} {v : ℂ} (i : ℕ)
    (hF : DifferentiableAt ℝ ((A.chart i) ∘ exponential w p) v) :
    fderiv ℝ (fun t : ℝ ↦ (A.chart i) (exponential w p (t • v))) 1 1 =
      fderiv ℝ ((A.chart i) ∘ exponential w p) v v := by
  let F := (A.chart i) ∘ exponential w p
  have hv : HasDerivAt (fun t : ℝ ↦ t • v) v 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hF' : HasFDerivAt F (fderiv ℝ F v) ((1 : ℝ) • v) := by
    simpa only [one_smul] using hF.hasFDerivAt
  have hC : HasDerivAt (fun t : ℝ ↦ F (t • v)) (fderiv ℝ F v v) 1 :=
    hF'.comp_hasDerivAt 1 hv
  have hd := hC.hasFDerivAt.fderiv
  simpa only [F, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) hd

variable [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M]

/-- An original exponential collision with opposite terminal radial
directions yields an exact geodesic loop. The geodesic can have a corner at
the basepoint, while its entire open traversal solves the original ODE. -/
theorem original_geodesic_loop_of_opposite_terminal_rays (hw : SmoothWeight M w)
    (hComplete : GeodesicallyComplete w) {p : M} {x y : ℂ}
    (hCollision : exponential w p x = exponential w p y) :
    let q := exponential w p x
    let i := chartIndex A q
    let F := (A.chart i) ∘ exponential w p
    DifferentiableAt ℝ F x → DifferentiableAt ℝ F y →
    fderiv ℝ F y y = -(fderiv ℝ F x x) →
    ∃ γ : ℝ → M, InitialGeodesic w p ((2 : ℝ) • x) γ ∧ γ 1 = p ∧
      curveLength w γ = ENNReal.ofReal (2 * (Real.sqrt (pointWeight w p) * ‖x‖)) ∧
      (∀ t : ℝ, γ t = exponential w p ((2 * t) • x)) ∧
      (∀ t : ℝ, γ t = exponential w p ((2 * (1 - t)) • y)) := by
  intro q i F hx hy hop
  let E := exponential w p
  let γ (t : ℝ) := E (t • x)
  let η (t : ℝ) := E (t • y)
  have hγ := initialGeodesic_original_exponential_line w hComplete p x
  have hη := initialGeodesic_original_exponential_line w hComplete p y
  let e := A.chart i
  let G := e ∘ γ
  let H := e ∘ η
  have hγ1 : γ 1 = q := by simp only [γ, one_smul, E, q]
  have hη1 : η 1 = q := by simpa only [η, one_smul, E, q] using hCollision.symm
  have hChart : q ∈ e.source := chartIndex_mem A q
  have hG : DifferentiableAt ℝ G 1 := by
    have hγs := hγ1.symm ▸ hChart
    exact (((hγ.1.2 i).1 1 hγs).contDiffAt
      (((A.chart i).open_source.preimage hγ.1.1).mem_nhds hγs)).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ H 1 := by
    have hηs := hη1.symm ▸ hChart
    exact (((hη.1.2 i).1 1 hηs).contDiffAt
      (((A.chart i).open_source.preimage hη.1.1).mem_nhds hηs)).differentiableAt (by simp)
  let α (t : ℝ) := γ (t + 1)
  let β (t : ℝ) := η ((-1 : ℝ) * t + 1)
  let v := fderiv ℝ F x x
  have hα : InitialGeodesic w q v α := by
    refine ⟨isGeodesicCurve_translate w hγ.1 1, ?_, ?_⟩
    · simpa only [α, zero_add] using hγ1
    · have hG' : DifferentiableAt ℝ G ((0 : ℝ) + 1) := by simpa only [zero_add] using hG
      change fderiv ℝ (fun t : ℝ ↦ G (t + 1)) 0 1 = v
      rw [fderiv_translate_time hG', zero_add]
      exact original_radial_time_velocity_eq w i hx
  have hβ : InitialGeodesic w q v β := by
    refine ⟨isGeodesicCurve_rescale w (isGeodesicCurve_translate w hη.1 1) (-1), ?_, ?_⟩
    · simpa only [β, mul_zero, zero_add] using hη1
    · have hH' : DifferentiableAt ℝ H ((-1 : ℝ) * 0 + 1) := by
        simpa only [mul_zero, zero_add] using hH
      change fderiv ℝ (fun t : ℝ ↦ H ((-1 : ℝ) * t + 1)) 0 1 = v
      rw [fderiv_affine_time hH', mul_zero, zero_add, neg_one_smul]
      have hDer : fderiv ℝ H 1 1 = fderiv ℝ F y y := original_radial_time_velocity_eq w i hy
      rw [hDer, hop, neg_neg]
  have hSame := original_initial_geodesic_unique w hw hα hβ
  have hγ2 : γ 2 = p := by
    have hh := congrArg (fun f : ℝ → M ↦ f 1) hSame
    change γ (1 + 1) = η ((-1 : ℝ) * 1 + 1) at hh
    norm_num at hh
    exact hh.trans hη.2.1
  let δ (t : ℝ) := γ (2 * t)
  have hδ : InitialGeodesic w p ((2 : ℝ) • x) δ := initialGeodesic_rescale w hγ 2
  have hδ1 : δ 1 = p := by simpa only [δ, mul_one] using hγ2
  have hC : IsC1Curve A δ := ⟨hδ.1.1, fun i ↦ (hδ.1.2 i).1.of_le (by simp)⟩
  refine ⟨δ, hδ, hδ1, ?_, fun _ ↦ rfl, ?_⟩
  · rw [original_curveLength_eq_intervalIntegral w hC]
    have hSpeed (t : ℝ) : curveSpeed w δ t = Real.sqrt (pointWeight w p) * ‖(2 : ℝ) • x‖ :=
      initialGeodesic_curveSpeed_eq w hδ hw t
    simp only [hSpeed, intervalIntegral.integral_const, sub_zero, one_smul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  · intro t
    have h := congrArg (fun f : ℝ → M ↦ f (2 * t - 1)) hSame
    change γ ((2 * t - 1) + 1) = η ((-1 : ℝ) * (2 * t - 1) + 1) at h
    rw [show 2 * t - 1 + 1 = 2 * t by ring,
      show (-1 : ℝ) * (2 * t - 1) + 1 = 2 * (1 - t) by ring] at h
    exact h

end WP.V5.Geometry.ConformalNormal.MetricConstruction
