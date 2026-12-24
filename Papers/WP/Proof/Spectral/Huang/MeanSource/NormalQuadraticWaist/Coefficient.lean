import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.Selector
import Papers.WP.Proof.Spectral.Huang.OrbitalQuadraticNative.SimpleRepetitionQuadratic
import Papers.WP.Proof.Spectral.Huang.OrbitalQuadraticNative.LiteralWaistRepetitions
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.QuadraticWaistIntegral
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.Identification
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Quadratic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.RetainedProof WP.V5.Spectral.CriticalCountProof
  WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.OrbitalQuadraticNativeProof
  WP.V5.Spectral.NativeQuadraticWaistProof MeasureTheory Set Real
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- The same actual inverse-genus first coefficient is extracted from the
normal all-E finite-coefficient construction, not the old weak selector. -/
theorem actual_orbital_first_quadratic_native {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (R : ℕ) (hR : 1 ≤ R) (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    huangCanonicalCoefficients G H A 1 2 f-2*huangCanonicalCoefficients G H A 1 1 f+
      huangCanonicalCoefficients G H A 1 0 f=
      repetitionIntegral f (fun x=>boundaryFactor 0 x/(4*Real.pi^2))+
        actualCarrierCoefficient G A 0 2 1 (by decide) 2 R 1 f T := by
  have h₂ := NormalBorderedRetained.actual_finite_coefficient_eq_canonical G H A Bsrc Wsrc Dsrc 2 R 1 f T B (by decide) hR hf
  have h₁ := NormalBorderedRetained.actual_finite_coefficient_eq_canonical G H A Bsrc Wsrc Dsrc 1 R 1 f T B (by decide) hR hf
  have h₀ := NormalBorderedRetained.actual_finite_coefficient_eq_canonical G H A Bsrc Wsrc Dsrc 0 R 1 f T B (by decide) hR hf
  have hs := actual_simple_first_quadratic_selector G R hR f T B hf
  have hn := nonsimple_first_quadratic_same_native G H A Bsrc Wsrc Dsrc R f T B hf
  unfold actualFiniteOrbitalCoefficient at h₂ h₁ h₀
  linarith

/-- Positive-cusp1,2,3 W2 agrees with the computed0,1,2 selector by the
precisely approved actual cusp quadratic prior and genuine OWN interpolation. -/
theorem actual_zero_based_difference_eq_w2 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (f : HuangTestSpace) :
    huangCanonicalCoefficients G H A 1 2 f-2*huangCanonicalCoefficients G H A 1 1 f+
      huangCanonicalCoefficients G H A 1 0 f=correctionW2 G H A f := by
  have h₀ := ActualMeanCorrection.actual_source_first_correction_quadratic G H A Bsrc Wsrc Dsrc 0 f
  have h₁ := ActualMeanCorrection.actual_source_first_correction_quadratic G H A Bsrc Wsrc Dsrc 1 f
  have h₂ := ActualMeanCorrection.actual_source_first_correction_quadratic G H A Bsrc Wsrc Dsrc 2 f
  change huangCanonicalCoefficients G H A 1 0 f=_ at h₀
  change huangCanonicalCoefficients G H A 1 1 f=_ at h₁
  change huangCanonicalCoefficients G H A 1 2 f=_ at h₂
  norm_num at h₀ h₁ h₂
  linarith

/-- Exact normal-source W2, with the literal oriented-waist term and the
SAME original021 filling fibre. Full physical support and repetitions remain. -/
theorem source_correction_w2_two_native_waist_integrals {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (R : ℕ) (hR : 1 ≤ R) (f : HuangTestSpace) (T B : ℝ) (hf : HuangTest f T B) :
    correctionW2 G H A f=
      (∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*literalWaistRepetitions f s)+
      (∫s in Ioi 0,(sinh (s/2)/(4*Real.pi^2))*nativeTwoCuspFilling G A (by decide) f T s) := by
  rw [←actual_zero_based_difference_eq_w2 G H A Bsrc Wsrc Dsrc f,
    actual_orbital_first_quadratic_native G H A Bsrc Wsrc Dsrc R hR f T B hf,
    simple_quadratic_integral_waist,
    quadratic_native_waist_all_cusps G A (by decide) 2 R hR f T]
  rw [Nat.choose_self,Nat.cast_one,one_mul]

end WP.V5.Spectral.NormalQuadraticWaist
