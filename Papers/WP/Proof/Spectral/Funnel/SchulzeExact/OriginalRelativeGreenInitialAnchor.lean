import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRelativeGreenGeometricDiagonal
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralRegularTraceAssembly

/-! The original compact-area and model corrections on the initial ray. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Spectral.ModelZeta
open scoped UpperHalfPlane NNReal



namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The original real relative integral with its compact identity, short
cylinder and full low spectral contributions removed gives exactly the
difference at the two points of the original logarithmic trace. -/
theorem original_real_relative_green_initial_anchor (F : NormalSourceFamily) (a : ℝ≥0)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ) (K : Set ℍ) (hK : MeasurableSet K)
    (hFin : ((volume : Measure ℍ).restrict
      (OrbitSurface.fundamentalDomain (sourceGroup a))) K ≠ ⊤) :
    let D := OrbitSurface.fundamentalDomain (sourceGroup a)
    let d (v : ℝ) : ℂ := 2 * (v : ℂ) - 1
    let P (v : ℝ) := logDeriv (fullSmallSpectralPolynomial F a) (v : ℂ) / d v
    let W (v : ℝ) := logDeriv (sourceEdgeFactor a) (v : ℂ) / d v
    Complex.ofReal (∫ z in D, originalCompactRelativeGreenDiagonal (sourceGroup a) K r w c z) -
        (c.re * Measure.real ((volume : Measure ℍ).restrict D) K : ℝ) -
        (W r - W w) - (P r - P w) =
      actualInitialGreenRegularLogTrace F a r / d r - actualInitialGreenRegularLogTrace F a w / d w := by
  intro D d P W
  have hd (v : ℝ) (hv : 1 < v) : d v ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [d, Complex.mul_re, Complex.sub_re] at h
    linarith
  have hInt := (original_real_relative_geometric_integral a r w hr hw c K hK hFin).2
  rw [hInt]
  push_cast
  have hRead (v : ℝ) (hv : 1 < v) :
      actualInitialGreenRegularLogTrace F a v / d v =
        ((actualHyperbolicGreenMass a v).toReal : ℂ) - W v - P v := by
    unfold actualInitialGreenRegularLogTrace W P
    push_cast
    change (d v * ((actualHyperbolicGreenMass a v).toReal : ℂ) -
      logDeriv (sourceEdgeFactor a) (v : ℂ) -
        logDeriv (fullSmallSpectralPolynomial F a) (v : ℂ)) / d v = _
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ (hd v hv)]
  rw [hRead r hr, hRead w hw]
  ring

end WP.V5.Spectral.SchulzeExact
