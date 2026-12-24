import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Stokes' calculation on a parametrized trace annulus for M.1.
The angular coordinate is normalized to one period. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open MeasureTheory Set

/-- The two angular seam integrals cancel when pulling a one-form back
along the trace of a homotopy through closed curves. -/
theorem trace_annulus_stokes
    (P Q dTimeQ dAngleP : ℝ → ℝ → ℝ)
    (hTime : Continuous (Function.uncurry dTimeQ))
    (hAngle : Continuous (Function.uncurry dAngleP))
    (hQ : ∀ t θ, HasDerivAt (fun s => Q s θ) (dTimeQ t θ) t)
    (hP : ∀ t θ, HasDerivAt (P t) (dAngleP t θ) θ)
    (hseam : ∀ t, P t 0 = P t 1) :
    (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, (dTimeQ t θ - dAngleP t θ)) =
      ∫ θ in (0 : ℝ)..1, (Q 1 θ - Q 0 θ) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hprod {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
      Integrable (Function.uncurry f) (μ.prod μ) := by
    change Integrable (Function.uncurry f)
      (((volume : Measure ℝ).restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1)))
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hQt (t : ℝ) : Continuous (dTimeQ t) :=
    hTime.comp (continuous_const.prodMk continuous_id)
  have hPt (t : ℝ) : Continuous (dAngleP t) :=
    hAngle.comp (continuous_const.prodMk continuous_id)
  have hQθ (θ : ℝ) : Continuous (fun t => dTimeQ t θ) :=
    hTime.comp (continuous_id.prodMk continuous_const)
  have hsplit (t : ℝ) :
      (∫ θ in (0 : ℝ)..1, (dTimeQ t θ - dAngleP t θ)) =
        (∫ θ in (0 : ℝ)..1, dTimeQ t θ) - ∫ θ in (0 : ℝ)..1, dAngleP t θ :=
    intervalIntegral.integral_sub ((hQt t).intervalIntegrable _ _)
      ((hPt t).intervalIntegrable _ _)
  have hQendpoint (θ : ℝ) : (∫ t in (0 : ℝ)..1, dTimeQ t θ) = Q 1 θ - Q 0 θ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hQ t θ)
      ((hQθ θ).intervalIntegrable _ _)
  have hPendpoint (t : ℝ) : (∫ θ in (0 : ℝ)..1, dAngleP t θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hP t θ)
      ((hPt t).intervalIntegrable _ _), hseam, sub_self]
  simp_rw [hsplit, hPendpoint, sub_zero, intervalIntegral.integral_of_le zero_le_one]
  change (∫ t, ∫ θ, dTimeQ t θ ∂μ ∂μ) = ∫ θ, (Q 1 θ - Q 0 θ) ∂μ
  rw [integral_integral_swap (hprod hTime)]
  simp_rw [show ∀ θ, (∫ t, dTimeQ t θ ∂μ) = Q 1 θ - Q 0 θ from fun θ => by
    simpa only [μ, intervalIntegral.integral_of_le zero_le_one] using hQendpoint θ]

/-- The Fermi area pullback on a trace annulus integrates to the difference
of the two boundary integrals of `ℓ sinh(r) dθ`. Angular derivatives are
taken in a lift of the circle coordinate. The seam hypothesis records
periodicity of the radial coordinate and the time component of that lift. -/
theorem fermi_trace_annulus_stokes
    (ℓ : ℝ) (r radialTime radialAngle angularTime angularAngle angularMixed : ℝ → ℝ → ℝ)
    (hContinuous : Continuous (Function.uncurry r))
    (hContinuousRadialTime : Continuous (Function.uncurry radialTime))
    (hContinuousRadialAngle : Continuous (Function.uncurry radialAngle))
    (hContinuousAngularTime : Continuous (Function.uncurry angularTime))
    (hContinuousAngularAngle : Continuous (Function.uncurry angularAngle))
    (hContinuousMixed : Continuous (Function.uncurry angularMixed))
    (hrTime : ∀ t θ, HasDerivAt (fun s => r s θ) (radialTime t θ) t)
    (hrAngle : ∀ t θ, HasDerivAt (r t) (radialAngle t θ) θ)
    (hAngleTime : ∀ t θ, HasDerivAt (fun s => angularAngle s θ) (angularMixed t θ) t)
    (hTimeAngle : ∀ t θ, HasDerivAt (angularTime t) (angularMixed t θ) θ)
    (hseam : ∀ t, r t 0 = r t 1 ∧ angularTime t 0 = angularTime t 1) :
    (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
      ℓ * Real.cosh (r t θ) *
        (radialTime t θ * angularAngle t θ - radialAngle t θ * angularTime t θ)) =
      ∫ θ in (0 : ℝ)..1,
        (ℓ * Real.sinh (r 1 θ) * angularAngle 1 θ -
          ℓ * Real.sinh (r 0 θ) * angularAngle 0 θ) := by
  let P t θ := ℓ * Real.sinh (r t θ) * angularTime t θ
  let Q t θ := ℓ * Real.sinh (r t θ) * angularAngle t θ
  let dTimeQ t θ :=
    ℓ * (Real.cosh (r t θ) * radialTime t θ) * angularAngle t θ +
      ℓ * Real.sinh (r t θ) * angularMixed t θ
  let dAngleP t θ :=
    ℓ * (Real.cosh (r t θ) * radialAngle t θ) * angularTime t θ +
      ℓ * Real.sinh (r t θ) * angularMixed t θ
  have hcosh := Real.continuous_cosh.comp hContinuous
  have hsinh := Real.continuous_sinh.comp hContinuous
  have hTime : Continuous (Function.uncurry dTimeQ) :=
    (continuous_const.mul (hcosh.mul hContinuousRadialTime)).mul
      hContinuousAngularAngle |>.add
        ((continuous_const.mul hsinh).mul hContinuousMixed)
  have hAngle : Continuous (Function.uncurry dAngleP) :=
    (continuous_const.mul (hcosh.mul hContinuousRadialAngle)).mul
      hContinuousAngularTime |>.add
        ((continuous_const.mul hsinh).mul hContinuousMixed)
  have hQ t θ : HasDerivAt (fun s => Q s θ) (dTimeQ t θ) t := by
    exact ((hrTime t θ).sinh.const_mul ℓ).fun_mul (hAngleTime t θ)
  have hP t θ : HasDerivAt (P t) (dAngleP t θ) θ := by
    exact ((hrAngle t θ).sinh.const_mul ℓ).fun_mul (hTimeAngle t θ)
  have hSeam t : P t 0 = P t 1 := by
    simp only [P, (hseam t).1, (hseam t).2]
  have hCurl t θ : dTimeQ t θ - dAngleP t θ = ℓ * Real.cosh (r t θ) *
      (radialTime t θ * angularAngle t θ - radialAngle t θ * angularTime t θ) := by
    dsimp [dTimeQ, dAngleP]
    ring
  simpa only [hCurl] using trace_annulus_stokes P Q dTimeQ dAngleP hTime hAngle hQ hP hSeam

end WP.Spectral.RelativeGeodesic
