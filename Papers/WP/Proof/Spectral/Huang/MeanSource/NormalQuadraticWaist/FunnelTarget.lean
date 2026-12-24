import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.Moments
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLOrbital

/-! The next geometric dictionary is an OWN target with no inhabitant. The
full primitive model orbital is literal; neither an eta nor a trace formula
is stipulated by this definition. The finite-area heat permission is unused. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
  WP.V5.Spectral.NativeQuadraticWaistProof WP.V5.Spectral.OrbitalQuadraticNativeProof
  WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Next

/-- Exact missing single-primitive native021 dictionary, under the same normal
source and the literal two-parabolic group. FullFilling must be identified
with nonwaist primitives; no such classification is a source field. -/
def nativeFunnelOrbitalIdentificationTarget {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (_Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    : Prop :=
  ∀ s : Waist, ∀ (f : ℝ→ℝ) (T B : ℝ), HuangTest f T B →
      literalWaistRepetitions f s.val+nativeTwoCuspFilling G A (by decide) f T s.val=
        actualSLFullOrbital (actualFunnelGroup s) f T

/-- The literal unscaled waist intensity from the source identity. This is
ordinary physical ds restricted to s>0 with w(s), not an arbitrary measure. -/
def physicalWaistWeightMeasure : MeasureTheory.Measure ℝ :=
  ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioi 0)).withDensity
    (fun s=>ENNReal.ofReal (Real.sinh (s/2)/(4*Real.pi^2)))

/-- The precise model multiplier pushforward, using the fixed actual Hecke
critical exponent energy. It contains no spectral trace formula. -/
def physicalModelMultiplierMeasure (b : HuangBump) : MeasureTheory.Measure ℝ :=
  physicalWaistWeightMeasure.map (fun s=>exceptionalMultiplier b (modelEnergy s))

/-- Paper-own exceptional-measure identification target, presently without an
inhabitant. Pinching zeta/Cauchy analysis and the native dictionary remain
explicit obligations, not new source fields or finite-area heat corollaries. -/
def actualExceptionalModelIdentificationTarget {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (_Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b) : Prop :=
  V.measureOnReal=physicalModelMultiplierMeasure b

end WP.V5.Spectral.NormalQuadraticWaist
