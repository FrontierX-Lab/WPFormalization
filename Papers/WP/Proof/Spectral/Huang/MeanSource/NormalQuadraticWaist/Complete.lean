import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.FillingIntegral
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleCoefficientIntegrability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.CriticalCountProof
  WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.SeparatingFirstProof
  WP.V5.Spectral.NativeQuadraticWaistProof WP.V5.Spectral.OrbitalQuadraticNativeProof
  MeasureTheory Set Real
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- The SAME actual W2 is one honest physical waist integral. Both signed
addends are proved integrable before combining. The native filling model is
not silently identified with a full primitive F_s orbital statistic. -/
theorem source_correction_w2_single_native_waist_integral {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (R : ℕ) (hR : 1 ≤ R) (f : HuangTestSpace) (T B : ℝ) (hf : HuangTest f T B) :
    correctionW2 G H A f=
      ∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*
        (literalWaistRepetitions f s+nativeTwoCuspFilling G A (by decide) f T s) := by
  have hw : IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*literalWaistRepetitions f s)
      (Ioi 0) volume := by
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
  have hn : IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*
      nativeTwoCuspFilling G A (by decide) f T s) (Ioi 0) volume :=
    (weighted_native_filling_integrable G H A Bsrc Wsrc Dsrc (by decide) f T B hf).integrableOn
  calc
    _ = (∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*literalWaistRepetitions f s)+
        (∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A (by decide) f T s) :=
      source_correction_w2_two_native_waist_integrals G H A Bsrc Wsrc Dsrc R hR f T B hf
    _ = ∫s in Ioi 0,((sinh (s/2)/(4*Real.pi^2))*literalWaistRepetitions f s+
        (sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A (by decide) f T s) :=
      (integral_add hw hn).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun s _=>by ring)

end WP.V5.Spectral.NormalQuadraticWaist
