import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingChartWeight
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactPhysicalTraceReadout

/-! The original normalized fourth-power weights match the chart
localization exactly, with the physical hyperbolic Jacobian. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set UnitAddTorus
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private abbrev Square := UnitAddTorus (Fin 2)

/-- The fourth-power quotient weight is observed through two copies
of the same physical cutoff. The remaining square is a continuous
multiplier carrying the exact hyperbolic area density. -/
theorem exists_actual_fourth_power_chart_weight
    {T : Type*} [TopologicalSpace T] (s : T → ℝ≥0) (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (η : ℂ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (V : Set ℂ) (hV : IsOpen V) (hVUpper : V ⊆ ActualPDE.upperHalfPlaneSet)
    (hηV : tsupport η ⊆ V) (a : T → ℂ → ℝ)
    (ha : ContinuousOn (uncurry a) (univ ×ˢ V))
    (g : ∀ t : T, ActualPDE.Surface (sourceGroup (s t)) → ℂ)
    (hg : ∀ t z, z ∈ physicalHalfOpenSquare c δ →
      g t (OrbitSurface.projection (sourceGroup (s t)) (UpperHalfPlane.ofComplex z)) =
        ((η z ^ 4 * a t z : ℝ) : ℂ)) :
    ∃ (W : T → C(Square, ℂ)) (ψ : T → ℂ → ℂ), Continuous W ∧
      (∀ t, Continuous (ψ t)) ∧
      (∀ t, W t =ᵐ[squareTorusMeasure]
        ψ t ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout) ∧
      ∀ t z, z ∈ physicalHalfOpenSquare c δ →
        ψ t z * (η z : ℂ) * conj (η z : ℂ) = (((δ ^ 2 / z.im ^ 2 : ℝ) : ℂ) *
          g t (OrbitSurface.projection (sourceGroup (s t)) (UpperHalfPlane.ofComplex z))) := by
  let b (z : ℂ) : ℂ := η z
  let f (t : T) (z : ℂ) : ℂ := ((δ ^ 2 / z.im ^ 2 * a t z : ℝ) : ℂ)
  let ψ (t : T) (z : ℂ) := b z ^ 2 * f t z
  have hb : Continuous b := Complex.continuous_ofReal.comp hη
  have hbEq : tsupport b = tsupport η := by
    unfold tsupport
    congr 1
    ext z
    simp only [Function.mem_support,b,Complex.ofReal_ne_zero]
  have hbC : HasCompactSupport b := by rwa [HasCompactSupport,hbEq]
  have hbI : tsupport b ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
    rwa [hbEq]
  have hbV : tsupport b ⊆ V := by rwa [hbEq]
  have hf : ContinuousOn (uncurry f) (univ ×ˢ V) := by
    have hIm : Continuous (fun p : T × ℂ => p.2.im ^ 2) :=
      (Complex.continuous_im.comp continuous_snd).pow 2
    have hDiv : ContinuousOn (fun p : T × ℂ => δ ^ 2 / p.2.im ^ 2) (univ ×ˢ V) :=
      continuousOn_const.div hIm.continuousOn (fun p hp => pow_ne_zero 2
        (show 0 < p.2.im from hVUpper hp.2).ne')
    exact Complex.continuous_ofReal.comp_continuousOn (hDiv.mul ha)
  have hψ := continuous_actual_supported_chart_weight b hb V hV hbV f hf
  have hZero : ∀ t z, z ∉ tsupport b → ψ t z = 0 := by
    intro t z hz
    simp [ψ,image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨W,hW,hWψ⟩ := exists_actual_periodic_chart_weight c δ hδ b hbC hbI ψ hψ hZero
  refine ⟨W,ψ,hW,fun t => hψ.comp (continuous_const.prodMk continuous_id),
    fun t => ae_of_all _ (hWψ t),?_⟩
  intro t z hz
  rw [hg t z hz]
  simp only [ψ,b,f,Complex.ofReal_pow,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

end WP.V5.Spectral.SchulzeExact
