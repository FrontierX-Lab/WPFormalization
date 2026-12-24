import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Geodesics
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The physical speed of an original atlas curve in any chart and its continuity. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M}

private theorem transition_source_at_point {i j : ℕ} {p : M}
    (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source) :
    (A.chart i) p ∈ ((A.chart i).symm.trans (A.chart j)).source := by
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨(A.chart i).map_source hi, ?_⟩
  change (A.chart i).symm ((A.chart i) p) ∈ (A.chart j).source
  rwa [(A.chart i).left_inv hi]

/-- The atlas cocycle preserves the physical norm of every tangent vector on
an overlap. The new coordinate vector is the complex transition derivative
applied to the original vector. -/
theorem coordinateSpeed_transition (w : AtlasWeight M A) {i j : ℕ} {p : M}
    (hi : p ∈ (A.chart i).source) (hj : p ∈ (A.chart j).source) (v : ℂ) :
    coordinateSpeed w i ((A.chart i) p) v =
      coordinateSpeed w j ((A.chart j) p)
        (deriv ((A.chart i).symm.trans (A.chart j)) ((A.chart i) p) * v) := by
  let d := deriv ((A.chart i).symm.trans (A.chart j)) ((A.chart i) p)
  have hWeight := w.transition i j ((A.chart i) p) (transition_source_at_point hi hj)
  rw [(A.chart i).left_inv hi] at hWeight
  have hRoot : Real.sqrt (w.weight i ((A.chart i) p)) =
      Real.sqrt (w.weight j ((A.chart j) p)) * ‖d‖ := by
    rw [hWeight, Real.sqrt_mul (w.positive j _ ((A.chart j).map_source hj)).le,
      Real.sqrt_sq (norm_nonneg d)]
  change Real.sqrt (w.weight i ((A.chart i) p)) * ‖v‖ =
    Real.sqrt (w.weight j ((A.chart j) p)) * ‖d * v‖
  rw [hRoot, norm_mul, mul_assoc]

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- The transition on the exact intersection of two charts from the analytic atlas. -/
theorem analytic_chart_transition (i j : ℕ) :
    ContDiffOn ℂ ω ((A.chart i).symm.trans (A.chart j))
      ((A.chart i).symm.trans (A.chart j)).source := by
  have hCompatible :
      (A.chart i).symm.trans (A.chart j) ∈ contDiffGroupoid ω 𝓘(ℂ, ℂ) :=
    IsManifold.compatible_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (A.mem_atlas i))
      (IsManifold.subset_maximalAtlas (A.mem_atlas j))
  simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    id_comp, comp_id, range_id, preimage_id, inter_univ] using hCompatible.1

/-- Read the derivative of the given C¹ curve in a second actual chart using
the holomorphic transition on the intersection of the two sources. -/
theorem chart_velocity_transition {γ : ℝ → M} (hγ : IsC1Curve A γ)
    {i j : ℕ} {t : ℝ} (hi : γ t ∈ (A.chart i).source)
    (hj : γ t ∈ (A.chart j).source) :
    fderiv ℝ ((A.chart j) ∘ γ) t 1 =
      deriv ((A.chart i).symm.trans (A.chart j)) ((A.chart i) (γ t)) *
        fderiv ℝ ((A.chart i) ∘ γ) t 1 := by
  let e := A.chart i
  let e' := A.chart j
  let T := e.symm.trans e'
  let z := e (γ t)
  have hSource : z ∈ T.source := transition_source_at_point hi hj
  have hTransition := analytic_chart_transition (A := A) i j
  have hComplex : DifferentiableAt ℂ (T : ℂ → ℂ) z :=
    (hTransition.differentiableOn (by simp) z hSource).differentiableAt
      (T.open_source.mem_nhds hSource)
  have hNear : γ ⁻¹' e.source ∈ 𝓝 t := (e.open_source.preimage hγ.1).mem_nhds hi
  have hPath : DifferentiableAt ℝ (e ∘ γ) t :=
    ((hγ.2 i).contDiffAt hNear).differentiableAt (by simp)
  have hEq : (e' ∘ γ) =ᶠ[𝓝 t] ((T : ℂ → ℂ) ∘ (e ∘ γ)) := by
    filter_upwards [hNear] with s hs
    change e' (γ s) = e' (e.symm (e (γ s)))
    rw [e.left_inv hs]
  have hReal := (hComplex.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hComp := (hReal.comp t hPath.hasFDerivAt).congr_of_eventuallyEq hEq
  change fderiv ℝ (e' ∘ γ) t 1 = _
  rw [hComp.fderiv]
  change (ContinuousLinearMap.toSpanSingleton ℂ (deriv (T : ℂ → ℂ) z))
    (fderiv ℝ (e ∘ γ) t 1) = deriv (T : ℂ → ℂ) z * fderiv ℝ (e ∘ γ) t 1
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

/-- The physical speed defined with `chartIndex` equals its formula in any
actual chart containing the point on the original curve. -/
theorem curveSpeed_eq_in_chart (w : AtlasWeight M A) {γ : ℝ → M} (hγ : IsC1Curve A γ)
    {i : ℕ} {t : ℝ} (hi : γ t ∈ (A.chart i).source) :
    curveSpeed w γ t = coordinateSpeed w i ((A.chart i) (γ t))
      (fderiv ℝ ((A.chart i) ∘ γ) t 1) := by
  let j := chartIndex A (γ t)
  have hj : γ t ∈ (A.chart j).source := chartIndex_mem A (γ t)
  change coordinateSpeed w j ((A.chart j) (γ t)) (fderiv ℝ ((A.chart j) ∘ γ) t 1) = _
  rw [coordinateSpeed_transition w hj hi, chart_velocity_transition hγ hj hi]

/-- The original speed is continuous on the full real domain of a globally
C¹ curve. Around each time a single actual chart computes that speed. -/
theorem continuous_curveSpeed (w : AtlasWeight M A) {γ : ℝ → M} (hγ : IsC1Curve A γ) :
    Continuous (curveSpeed w γ) := by
  rw [continuous_iff_continuousAt]
  intro t
  let i := chartIndex A (γ t)
  let e := A.chart i
  let S := γ ⁻¹' e.source
  let z := e ∘ γ
  have ht : t ∈ S := chartIndex_mem A (γ t)
  have hS : IsOpen S := e.open_source.preimage hγ.1
  have hz : ContDiffOn ℝ 1 z S := hγ.2 i
  have hzTarget : MapsTo z S e.target := fun _ hs ↦ e.map_source hs
  have hWeight : ContinuousOn (fun s ↦ w.weight i (z s)) S :=
    (w.continuous i).comp hz.continuousOn hzTarget
  have hVelocity : ContinuousOn (fun s ↦ fderiv ℝ z s (1 : ℝ)) S :=
    (hz.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hSpeed : ContinuousOn (fun s ↦ coordinateSpeed w i (z s) (fderiv ℝ z s 1)) S :=
    (Real.continuous_sqrt.comp_continuousOn' hWeight).mul hVelocity.norm
  refine (hSpeed.continuousAt (hS.mem_nhds ht)).congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds ht] with s hs
  exact curveSpeed_eq_in_chart w hγ hs

end WP.V5.Geometry.ConformalNormal.MetricConstruction
