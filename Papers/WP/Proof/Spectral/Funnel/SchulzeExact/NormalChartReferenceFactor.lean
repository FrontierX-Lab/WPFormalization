import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedSandwich
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualChartNegativeResolvent

/-! The same original reference inverse gives the actual Fourier
factor on each waist and one fixed explicit chart norm bound. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Set MeasureTheory UnitAddTorus
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

/-- The actual smooth chart readout composed with the fixed original
negative inverse has the genuine torus Hilbert–Schmidt factor. -/
theorem actual_normal_reference_cutoff_fourier_factor
    (F : NormalSourceFamily) (s : ℝ≥0) (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (B M : ℝ) (M₀ : ℝ≥0) (hB : 0 ≤ B)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ 2 η)
    (hSupp : tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (hUpSupp : tsupport η ⊆ ActualPDE.upperHalfPlaneSet)
    (hBound : ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z‖ ≤ (M₀ : ℝ))
    (hCutoff : let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
      ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
        ‖-(k * η z * ((z.im : ℂ)^2)⁻¹)‖ ≤ M ∧
        ‖(2*k) * chartDirectionalDerivative 1 η z‖ ≤ M ∧
        ‖(2*k) * chartDirectionalDerivative I η z‖ ≤ M) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := OrbitSurface.projection (sourceGroup s) ∘ UpperHalfPlane.ofComplex
    ∃ U V : normalSourceHilbert F s →L[ℂ] SquareL2,
      (∀ u : normalSourceHilbert F s, U u =ᵐ[squareTorusMeasure] fun t => η (p t) * u (q (p t))) ∧
      ‖U‖ ≤ δ⁻¹ * (M₀ : ℝ) * B ∧
      ‖V‖ ≤ Real.sqrt (5 * (δ⁻¹ ^ 2 * (4 * M ^ 2 * (B ^ 2 + 1)))) ∧
      U.comp (normalSourceReferenceInverse F s) = compactChartFourierSmoothing.comp V := by
  dsimp only
  let _ := F.discrete s
  let _ := F.free s
  obtain ⟨_,hS,_,hLeft,hRight⟩ := normalSourceReferenceInverse_spec F s
  exact actual_shifted_resolvent_chart_fourier_factor (sourceGroup s) (F.graph s)
    (normalSourceReferenceInverse F s) hS hRight hLeft c δ hδ B M M₀ hB hUpper hHeight hInj
    η hη hSupp hUpSupp hBound hCutoff

end WP.V5.Spectral.SchulzeExact
