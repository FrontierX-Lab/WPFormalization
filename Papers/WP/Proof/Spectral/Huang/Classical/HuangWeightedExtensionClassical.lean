import Papers.WP.Proof.Spectral.Huang.OddMeasure
import Papers.WP.Proof.Spectral.Huang.WeakPointwiseOdd
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtensionObjects
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.Complete

/-! Independent original Huang arXiv:2611.01477v1 Lemma6.10 and Theorem6.11,
printedpp54--56, equations6.53--6.59, read in full including proofs.
Lemma6.10 constructs the unique compactly supported weighted distributions
from the original coefficientnorm bound via smooth Chebyshev expansion.
Theorem6.11 constructs positive Radon measures by FIRST fixing n in its genus
limit, then extracting the highest cusp term. It is not the v5 growing-cusp
mean and does not identify any funnel measure or exclude an atom at a.
The representation on AboveOne preserves local finiteness only on (1,∞).
-/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External

theorem original_weighted_extension_exists {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    Nonempty (SourceWeightedExtension G H A b) := by
  exact WeightedExtension.weighted_extension_constructed G H A b

/-- The uniqueness in Lemma6.10 identifies every extension of the specified
original polynomial data with the published one; Theorem6.11 then applies.
No growing n/genus assertion is among the hypotheses or conclusions. -/
theorem original_exceptional_measure_exists {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump)
    (d : SourceWeightedExtension G H A b) :
    Nonempty (ExceptionalMeasureRepresentation d) := by
  let h := huangClassicalPolynomialData G H A b
  exact OriginalDetector.odd_measure d h
    (WP.V5.AmbientSpectral.weak_pointwise_odd_trace G H A b h.length h.bound h.length_ge_one
      h.bound_nonneg h.multiplier_gt_one h.convolution_tests)

def sourceWeightedExtension {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) :
    SourceWeightedExtension G H A b := Classical.choice (original_weighted_extension_exists G H A b)

def sourceExceptionalMeasure {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ExceptionalMeasureRepresentation (sourceWeightedExtension G H A b) :=
  Classical.choice (original_exceptional_measure_exists G H A b (sourceWeightedExtension G H A b))

end WP.V5.Spectral.CriticalMeanProof
