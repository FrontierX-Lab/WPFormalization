import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBinomialOriginal

/-! The original Huang detector and its scalar bounds, as proved for the
literal finite binomial polynomial and quotient. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.Classical

theorem binomial_scalar : ActualTraceReview.binomialScalarTarget :=
  ActualTraceReview.actual_binomial_detector_scalars

end WP.V5.Spectral.Classical
