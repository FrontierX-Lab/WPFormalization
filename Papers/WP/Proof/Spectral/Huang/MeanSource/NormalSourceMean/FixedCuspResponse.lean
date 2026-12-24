import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.FixedCuspRadon
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.Complete

/-! The detector response (J.28) from the proved fixed-cusp Radon measure. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.BorderedSource
open DetectorProof CriticalCountProof ActualResponse MeasureTheory

/-- The exact all-cusp bound (J.28), with its second-difference version,
using the proved local Radon representation on the actual spectral source. -/
theorem actual_detector_response_of_fixed_cusp_trace {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (Dsrc : ClassicalBorderedWPSource W A.bordered)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (ε : ℝ) (hε : 0 < ε) (hεq : ε < 1/4) : ActualDetectorResponseBound A b ε := by
  obtain ⟨E⟩ := ActualSourceWeighted.actual_source_weighted_extension G H A B W Dsrc b
  refine actual_degree_independent_detector_response_of_fixed G H A B W Dsrc b E ε ?_
  intro n hn
  have hn₀ := (Finset.mem_Icc.mp hn).1
  obtain ⟨μ,hLoc,_hReg,hSupp,hRep⟩ := fixed_cusp_weighted_radon G H A B W Dsrc S R b d E n hn₀
  let : IsLocallyFiniteMeasure μ := hLoc
  exact actual_fixed_detector_response_of_radon G H A B W Dsrc b E n hn₀ μ hSupp hRep ε hε hεq

end WP.V5.Spectral.NormalSourceMean
