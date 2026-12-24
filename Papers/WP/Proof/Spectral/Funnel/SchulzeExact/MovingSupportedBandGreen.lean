import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingMeasuredBandGreenContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalAbelGreenKernelContinuity

/-! The moving exact band coefficients stay continuous when the fixed
physical measure is carried by a compact subset of its area plane. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- The exact compact physical band coefficient can be tested in its
ambient measured area plane, retaining the same integral and support. -/
theorem continuous_actual_original_green_supported_band_pair
    {T X : Type*} [TopologicalSpace T] [CompactSpace T] [FirstCountableTopology T]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : Set X) (hD : IsCompact D) (hDM : MeasurableSet D)
    (hFull : ∀ᵐ x ∂μ, x ∈ D) (s : T → ℝ≥0) (hs : Continuous s) (p : T × X → ℍ)
    (hp : ContinuousOn p (univ ×ˢ D)) (hPM : ∀ t, Measurable (fun x => p (t,x)))
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (f g : X → ℂ) (hf : Integrable f μ) (hg : Integrable g μ) :
    let P := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
    Continuous (fun t : T =>
      let Γ := sourceGroup (s t)
      let π := OrbitSurface.projection Γ
      ∫ z : X × X, conj (g z.1) *
        (orbitRegularizedGreenDifferenceKernel Γ P (π (p (t,z.1))) (π (p (t,z.2))) * f z.2)
          ∂μ.prod μ) := by
  intro P
  let ν : Measure D := Measure.comap Subtype.val μ
  have hν : MeasurePreserving (Subtype.val : D → X) ν μ := by
    refine ⟨measurable_subtype_coe,?_⟩
    rw [show ν = Measure.comap Subtype.val μ from rfl,map_comap_subtype_coe hDM,
      Measure.restrict_eq_self_of_ae_mem hFull]
  let : IsFiniteMeasure ν := ⟨by
    change ν univ < ∞
    have hEq := hν.measure_preimage (s := (univ : Set X)) MeasurableSet.univ
    rw [preimage_univ] at hEq
    rw [hEq]
    exact measure_lt_top μ univ⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let q (a : T × D) : ℍ := p (a.1,a.2.val)
  have hq : Continuous q := hp.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun a => ⟨mem_univ _,a.2.property⟩)
  have hCont := continuous_actual_original_green_moving_band_pair ν ν s hs q q hq hq
    r w hr hw (f ∘ Subtype.val) (g ∘ Subtype.val)
    (hν.integrable_comp_of_integrable hf) (hν.integrable_comp_of_integrable hg)
  apply hCont.congr
  intro t
  let Γ := sourceGroup (s t)
  let π := OrbitSurface.projection Γ
  let K := orbitRegularizedGreenDifferenceKernel Γ P
  let F (z : X × X) := conj (g z.1) * (K (π (p (t,z.1))) (π (p (t,z.2))) * f z.2)
  have hMap := hν.prod hν
  change (∫ z : D × D, F (z.1.val,z.2.val) ∂ν.prod ν) = ∫ z : X × X, F z ∂μ.prod μ
  exact hMap.integral_comp ((MeasurableEmbedding.subtype_coe hDM).prodMap
    (MeasurableEmbedding.subtype_coe hDM)) F

end WP.V5.Spectral.SchulzeExact
