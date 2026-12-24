import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactPhysicalTraceReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalAbelGreenKernelContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWeightedCompactChartWindow

/-! The same original compact physical weighted trace provides the
reduced complex continuation and the literal real initial value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory UnitAddTorus InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology InnerProductSpace ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel
open WP.V5.Spectral.ModelZeta

namespace WP.V5.Spectral.SchulzeExact

private abbrev Square := UnitAddTorus (Fin 2)

set_option maxHeartbeats 1300000 in
-- The chart observations and their exact Green readouts use the dependent original Hilbert family.
/-- For one physical square on a compact waist window, the exact
weighted initial Abel diagonal has the jointly continuous original
reduced spectral continuation with the same observed small mode. -/
theorem exists_actual_original_weighted_compact_relative_trace
    (T : Set ℝ≥0) (hT : IsCompact T) (w : ℝ) (hw : 1 < w)
    (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (B M : ℝ) (M₀ : ℝ≥0) (hB : 0 ≤ B)
    (O : Set ℂ) (hO : IsOpen O) (hOS : O ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηO : tsupport η ⊆ O)
    (hηI : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (hBound : ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z‖ ≤ (M₀ : ℝ))
    (hCutoff : let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
      ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
        ‖-(k * η z * ((z.im : ℂ)^2)⁻¹)‖ ≤ M ∧
        ‖(2*k)*chartDirectionalDerivative 1 η z‖ ≤ M ∧
        ‖(2*k)*chartDirectionalDerivative Complex.I η z‖ ≤ M)
    (W : T → C(Square, ℂ)) (hW : Continuous W) (ψ : T → ℂ → ℂ)
    (hψ : ∀ s, Continuous (ψ s))
    (hWψ : ∀ s, W s =ᵐ[squareTorusMeasure]
      ψ s ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout)
    (g : ∀ s : T, ActualPDE.Surface (sourceGroup s) → ℂ) (hg : ∀ s, Measurable (g s))
    (hOff : ∀ s : T, let q := OrbitSurface.projection (sourceGroup s) ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare c δ, g s x = 0)
    (hScale : ∀ s : T, let q := OrbitSurface.projection (sourceGroup s) ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        ψ s z * η z * conj (η z) = (((δ ^ 2 / z.im ^ 2 : ℝ) : ℂ) * g s (q z)))
    (u : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s : T, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s)) :
    ∃ L : T → ℂ → ℂ,
      (∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : T × RightSpectralParameter => L p.1 p.2.val) ∧
      ∀ (s : T) (r : ℝ), 1 < r →
        let Γ := sourceGroup s
        let _ := literalNormalSourceFamily.discrete s
        let _ := literalNormalSourceFamily.free s
        let D := OrbitSurface.fundamentalDomain Γ
        let π := OrbitSurface.projection Γ
        let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
        let K := orbitRegularizedGreenDifferenceKernel Γ
          (originalInitialGreenDifferenceProfile r w d)
        let pole (v : ℝ) := ((modelEnergy s.val.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
        (∫ x in D, g s (π x) * K (π x) (π x)) = L s (r : ℂ) +
          (pole r - pole w) * (∫ x in D, g s (π x) * (conj (u s (π x)) * u s (π x))) := by
  let X (s : T) := physicalContinuousWeightOperator squareTorusMeasure (W s)
  have hX : Continuous X :=
    (physicalContinuousWeightOperator squareTorusMeasure).continuous.comp hW
  obtain ⟨U,V,L,hU,hUV,hRead,hLA,hLC⟩ := exists_actual_weighted_compact_chart_window_trace T hT
    c δ hδ B M M₀ hB O hO hOS hUpper hHeight hInj η hη hηc hηO hηI hBound hCutoff X hX
  let R (s : T) (z : ℂ) := L s z - L s (w : ℂ)
  let w₀ : RightSpectralParameter := ⟨(w : ℂ), (by norm_num : (1 / 2 : ℝ) < 1).trans hw⟩
  have hRef : Continuous (fun p : T × RightSpectralParameter => L p.1 (w : ℂ)) :=
    hLC.comp (continuous_fst.prodMk (continuous_const (y := w₀)))
  refine ⟨R,fun s z hz => (hLA s z hz).sub analyticAt_const,hLC.sub hRef,?_⟩
  intro s r hr
  let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
  have hKernel := continuous_actual_original_abel_green_kernel s.val r w hr hw
  have hReal := actual_compact_weighted_relative_trace_fundamental_domain T s r w hr hw
    hwRef d hKernel c δ hδ B O hO hOS hUpper hHeight hInj η hη hηc hηO hηI
    U (V s) (hUV s) hU (W s) (ψ s) (hψ s) (hWψ s) (g s) (hg s) (hOff s)
    (hScale s) (u s) (hu s)
  dsimp only [R]
  rw [hRead s (r : ℂ),hRead s (w : ℂ)]
  exact sub_eq_iff_eq_add.mp hReal.symm

end WP.V5.Spectral.SchulzeExact
