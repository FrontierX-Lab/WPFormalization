import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalGreenNegativeMatrix

/-! The original real Green difference is paired on two actual
measured compact cells, whose physical lifts may move. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet WP.V5.Task2.CriticalMoving

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

private theorem integral_restrict_of_pointwise_zero_off {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : Set X) (hV : MeasurableSet V)
    (f : X → ℂ) (hf : ∀ x ∉ V, f x = 0) :
    (∫ x, f x ∂μ) = ∫ x in V, f x ∂μ := by
  rw [← integral_indicator hV]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
    · rw [hf x hx,indicator_of_notMem hx])

set_option maxHeartbeats 1100000 in
/-- A measured original chart directly reads both variables of the
actual signed two-resolvent matrix. Its reference measures are the
actual original quotient measures, including the exact restrictions. -/
theorem actual_original_signed_green_pairing_measured_cells
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (P : ℝ → ℂ) (hP : P = Function.update (fun d : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) d-freeHyperbolicGreenProfile (w : ℂ) d) 0 c)
    (hK : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel (sourceGroup s) P)))
    (μ : Measure X) (ν : Measure Y) (q : X → OrbitSurface (sourceGroup s))
    (p : Y → OrbitSurface (sourceGroup s))
    (B C : Set (OrbitSurface (sourceGroup s))) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hq : MeasurePreserving q μ ((OrbitSurface.area (sourceGroup s)).restrict B))
    (hp : MeasurePreserving p ν ((OrbitSurface.area (sourceGroup s)).restrict C))
    (u v : OrbitSurface (sourceGroup s) → ℂ) (hu : Continuous u) (hv : Continuous v)
    (huK : HasCompactSupport u) (hvK : HasCompactSupport v)
    (huOff : ∀ x ∉ B, u x = 0) (hvOff : ∀ x ∉ C, v x = 0)
    (f : X → ℂ) (g : Y → ℂ)
    (hf : ∀ᵐ x ∂μ, u (q x) = f x) (hg : ∀ᵐ y ∂ν, v (p y) = g y)
    (M : ℝ) (hM : ∀ x, ‖u x‖ ≤ M) :
    inner ℂ ((hv.memLp_of_hasCompactSupport hvK).toLp v)
      ((literalSourceSphericalGreen s r hr - literalSourceSphericalGreen s w hw)
        ((hu.memLp_of_hasCompactSupport huK).toLp u)) =
      ∫ y, conj (g y) *
        (∫ x, orbitRegularizedGreenDifferenceKernel (sourceGroup s) P (p y) (q x) * f x ∂μ) ∂ν := by
  let Γ := sourceGroup s
  let l := literalSourceSurfaceSL2Lift s
  let : DiscreteTopology l.group := literalNormalSourceFamily.discrete s
  let : IsCancelSMul l.group ℍ := literalNormalSourceFamily.free s
  let π := OrbitSurface.projection Γ
  let η := OrbitSurface.area Γ
  let D := dirichletCell Γ UpperHalfPlane.I
  let K := orbitRegularizedGreenDifferenceKernel Γ P
  have hD : MeasurePreserving π (volume.restrict D) η :=
    ⟨(OrbitSurface.continuous_projection Γ).measurable,
      (OrbitSurface.area_eq_map_restrict Γ
        (isFundamentalDomain_dirichletCell Γ UpperHalfPlane.I)).symm⟩
  have hU : MemLp u 2 (OrbitSurface.area Γ) := hu.memLp_of_hasCompactSupport huK
  have hV : MemLp v 2 (OrbitSurface.area Γ) := hv.memLp_of_hasCompactSupport hvK
  have h := actual_regularized_green_inner_dirichlet (literalSourceSurfaceGroup s) l r w hr hw c
    u v hu hv huK hvK hU hV M hM
  change _ = ∫ z, inner ℂ (v z) (∫ x in D,
    orbitRegularizedGreenDifferenceKernel Γ
      (Function.update (fun d : ℝ => freeHyperbolicGreenProfile (r : ℂ) d -
        freeHyperbolicGreenProfile (w : ℂ) d) 0 c) z (π x) * u (π x)) ∂η at h
  rw [← hP] at h
  let R (z : OrbitSurface Γ) := ∫ x in tsupport u, K z x * u x ∂η
  have hInner (z : OrbitSurface Γ) : (∫ x in D, K z (π x) * u (π x)) = R z := by
    let F (x : OrbitSurface Γ) := K z x * u x
    have hF : Continuous F := (hK.comp (continuous_const.prodMk continuous_id)).mul hu
    calc
      _ = ∫ x, F x ∂η := by
        rw [← hD.map_eq]
        exact (integral_map hD.measurable.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := integral_restrict_of_pointwise_zero_off η (tsupport u) isClosed_closure.measurableSet F
        (fun x hx => by simp [F,image_eq_zero_of_notMem_tsupport hx])
  have hR : Continuous R :=
    continuous_parametric_integral_of_continuous
      (show Continuous (Function.uncurry (fun (z x : OrbitSurface Γ) => K z x * u x)) from
        hK.mul (hu.comp continuous_snd)) huK
  have hRRead (y : Y) :
      R (p y) = ∫ x, K (p y) (q x) * f x ∂μ := by
    let F (x : OrbitSurface Γ) := K (p y) x * u x
    have hF : Continuous F := (hK.comp (continuous_const.prodMk continuous_id)).mul hu
    calc
      _ = ∫ x, F x ∂η :=
        (integral_restrict_of_pointwise_zero_off η (tsupport u) isClosed_closure.measurableSet F
          (fun x hx => by simp [F,image_eq_zero_of_notMem_tsupport hx])).symm
      _ = ∫ x in B, F x ∂η := integral_restrict_of_pointwise_zero_off η B hB F
        (fun x hx => by simp [F,huOff x hx])
      _ = ∫ x, F (q x) ∂μ := by
        rw [← hq.map_eq]
        exact integral_map hq.measurable.aemeasurable hF.aestronglyMeasurable
      _ = _ := integral_congr_ae (hf.mono (fun x hx => by simp only [F,hx]))
  let J (z : OrbitSurface Γ) := inner ℂ (v z) (R z)
  have hJ : Continuous J := hv.inner hR
  rw [ContinuousLinearMap.sub_apply]
  calc
    _ = ∫ z, inner ℂ (v z) (∫ x in D, K z (π x) * u (π x)) ∂η := h
    _ = ∫ z, J z ∂η := integral_congr_ae (ae_of_all _ (fun _ => congrArg (inner ℂ _) (hInner _)))
    _ = ∫ z in C, J z ∂η := integral_restrict_of_pointwise_zero_off η C hC J
      (fun z hz => by simp [J,hvOff z hz])
    _ = ∫ y, J (p y) ∂ν := by
      rw [← hp.map_eq]
      exact integral_map hp.measurable.aemeasurable hJ.aestronglyMeasurable
    _ = _ := integral_congr_ae (hg.mono (fun y hy => by
      change inner ℂ (v (p y)) (R (p y)) = _
      rw [RCLike.inner_apply,hy,hRRead]
      exact mul_comm _ _))

end WP.V5.Spectral.SchulzeExact
