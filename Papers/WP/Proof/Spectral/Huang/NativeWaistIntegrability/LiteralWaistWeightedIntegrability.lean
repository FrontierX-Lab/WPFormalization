import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.FillingIntegral
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleCoefficientIntegrability

noncomputable section
universe u v
namespace WP.V5.Spectral.NativeWaistIntegrabilityProof
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.SeparatingFirstProof
  WP.V5.Spectral.OrbitalQuadraticNativeProof MeasureTheory Set Real

/-- Honest positive-length integrability of the literal oriented-waist term,
transported from the SAME native simple coefficient functions. Equality of
integral values is not used as an integrability argument. -/
theorem weighted_literal_waist_integrable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*literalWaistRepetitions f s) (Ioi 0) volume := by
  have h₂:=actual_simple_coefficient_integrable P G 2 1 1 (by decide) f T B hf
  have h₁:=actual_simple_coefficient_integrable P G 1 1 1 (by decide) f T B hf
  have h₀:=actual_simple_coefficient_integrable P G 0 1 1 (by decide) f T B hf
  have hc:IntegrableOn (fun s:ℝ=>
      repetitionSeries f (simpleVolumeCoefficient G 2 1 1) s-
        2*repetitionSeries f (simpleVolumeCoefficient G 1 1 1) s+
          repetitionSeries f (simpleVolumeCoefficient G 0 1 1) s) (Ioi 0) volume :=
    (h₂.sub (h₁.const_mul 2)).add h₀
  apply hc.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  calc
    _ = repetitionSeries f (fun x=>simpleVolumeCoefficient G 2 1 1 x-
        2*simpleVolumeCoefficient G 1 1 1 x+simpleVolumeCoefficient G 0 1 1 x) s :=
      (repetition_series_linear_three f T hf.2.2.2.2.2 _ _ _ s hs).symm
    _ = repetitionSeries f (fun x=>boundaryFactor 0 x/(4*Real.pi^2)) s := by
      unfold repetitionSeries
      apply tsum_congr
      intro j
      unfold repetitionTerm
      dsimp only
      rw [simple_first_second_difference G 1 le_rfl s hs.le]
    _ = _ := simple_quadratic_series_waist f s hs

end WP.V5.Spectral.NativeWaistIntegrabilityProof
