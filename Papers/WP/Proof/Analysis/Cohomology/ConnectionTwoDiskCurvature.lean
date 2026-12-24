import Papers.WP.Proof.Analysis.Cohomology.ProjectiveTwoDiskIntegral
import Papers.WP.Proof.Geometry.ActualLineConnectionCurvature

noncomputable section
namespace WP.Geometry.ProjectiveDiskIntegral
open ProjectiveDeRham ProjectiveStokes LineConnection MeasureTheory Set Metric
open ContinuousAlternatingMap
open scoped ContDiff

/-- The actual local connection one-form, with the smoothness furnished by the standard
Mathlib smooth-connection class on the original O(1). -/
def smoothConnectionChart (D : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) :
    SmoothForms.smoothForms ℂ ℂ 1 :=
  ⟨connectionChartForm D i,connectionChartForm_smooth D i⟩

theorem actualCurvature_chart_density (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) (z : ℂ) :
    formDensity (actualCurvature D hD) i z =
      extDeriv (smoothConnectionChart D i).val z ![1,Complex.I] := by
  change ((actualCurvature D hD).val i).val z ![1,Complex.I] = _
  rw [←globalTensorPatchPullback_eq,actualCurvature_pullback]
  rfl

/-- The curvature of any actual smooth complex-compatible connection decomposes into
the exterior derivatives of its own two chart connection forms over the true two disks. -/
theorem actualCurvature_two_disks (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (R : ℝ) (hR : 0<R) :
    projectiveIntegral (actualCurvature D hD) =
      (∫ z in closedBall (0:ℂ) R,
        extDeriv (smoothConnectionChart D false).val z ![1,Complex.I]) +
      ∫ z in closedBall (0:ℂ) R⁻¹,
        extDeriv (smoothConnectionChart D true).val z ![1,Complex.I] := by
  rw [projectiveIntegral_two_disks _ R hR]
  simp_rw [actualCurvature_chart_density]

theorem actualCurvature_two_unit_disks (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] :
    projectiveIntegral (actualCurvature D hD) =
      (∫ z in closedBall (0:ℂ) 1,
        extDeriv (smoothConnectionChart D false).val z ![1,Complex.I]) +
      ∫ z in closedBall (0:ℂ) 1,
        extDeriv (smoothConnectionChart D true).val z ![1,Complex.I] := by
  simpa only [inv_one] using actualCurvature_two_disks D hD 1 zero_lt_one

/-- This is a decomposition of the old quotient pairing, before any evaluation or
curvature normalization. It supplies the actual integral input to disk Stokes. -/
theorem actualCurvature_pairing_two_disks (D : Connection) (hD : ComplexCompatible D)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (R : ℝ) (hR : 0<R) :
    normalizedPairing (twoClass (actualCurvature D hD)) =
      Complex.I/(2*Real.pi) *
        ((∫ z in closedBall (0:ℂ) R,
          extDeriv (smoothConnectionChart D false).val z ![1,Complex.I]) +
        ∫ z in closedBall (0:ℂ) R⁻¹,
          extDeriv (smoothConnectionChart D true).val z ![1,Complex.I]) := by
  change Complex.I/(2*Real.pi) * projectiveIntegral (actualCurvature D hD) = _
  rw [actualCurvature_two_disks D hD R hR]

end WP.Geometry.ProjectiveDiskIntegral
