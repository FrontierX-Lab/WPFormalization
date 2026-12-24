import Papers.WP.Proof.Spectral.Huang.OrbitalQuadraticNative.RepetitionSecondDifference
import Papers.WP.Proof.Spectral.Huang.SeparatingFirst.SimpleFirstQuadratic
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleOrbitalError

noncomputable section
universe u v
namespace WP.V5.Spectral.OrbitalQuadraticNativeProof
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.SeparatingFirstProof

/-- Actual simple orbital coefficient selector on all source-valid signed
Borel tests. Every repetition integrability fact is obtained from the existing
proved native theorem; no average/limit/atomic-test hypothesis is inserted. -/
theorem actual_simple_first_quadratic_selector {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (R:ℕ)(hR:1 ≤ R)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    actualSimpleCoefficient G 2 R 1 f-2*actualSimpleCoefficient G 1 R 1 f+
      actualSimpleCoefficient G 0 R 1 f=
      repetitionIntegral f (fun x=>boundaryFactor 0 x/(4*Real.pi^2)) := by
  have h₂:=actual_simple_coefficient_integrable P G 2 R 1 (by decide) f T B hf
  have h₁:=actual_simple_coefficient_integrable P G 1 R 1 (by decide) f T B hf
  have h₀:=actual_simple_coefficient_integrable P G 0 R 1 (by decide) f T B hf
  change repetitionIntegral f (simpleVolumeCoefficient G 2 R 1)-
    2*repetitionIntegral f (simpleVolumeCoefficient G 1 R 1)+
      repetitionIntegral f (simpleVolumeCoefficient G 0 R 1)=_
  rw [←repetition_integral_linear_three f T hf.2.2.2.2.2 _ _ _ h₂ h₁ h₀]
  exact repetition_integral_congr f _ _ (fun x hx=>simple_first_second_difference G R hR x hx.le)

end WP.V5.Spectral.OrbitalQuadraticNativeProof
