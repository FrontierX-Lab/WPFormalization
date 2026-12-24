import Papers.WP.Proof.Spectral.Huang.RecordSource.FillingCutoffIndependence
import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierTypeUniform

noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof Finset MeasureTheory

lemma carrier_fibre_cutoff_independent {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (B:HuangBorderedModuliFamily.{u,v,w} G)(h a k:ℕ)(hs:Stable h (a+k))
    (x:Fin k→ℝ)(f:ℝ→ℝ)(T U:ℝ)
    (hT:∀z,T < |z| → f z=0)(hU:∀z,U < |z| → f z=0) :
    huangCarrierFibre G B h a k hs x f T=huangCarrierFibre G B h a k hs x f U := by
  rcases le_total T U with hTU | hUT
  · exact carrier_fibre_cutoff_mono G B h a k hs x f hTU hT
  · exact (carrier_fibre_cutoff_mono G B h a k hs x f hUT hU).symm

/-- The literal intrinsic RHS carrier contribution has no cutoff dependence.
This is not a claim about the expectation of an actual carrier CLASS. -/
theorem carrier_integral_cutoff_independent {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (B:HuangBorderedModuliFamily.{u,v,w} G)(g n h a k:ℕ)(hs:Stable h (a+k))
    (f:ℝ→ℝ)(T U:ℝ)(hT:∀z,T < |z| → f z=0)(hU:∀z,U < |z| → f z=0) :
    huangCarrierIntegral G B g n h a k hs f T=huangCarrierIntegral G B g n h a k hs f U := by
  unfold huangCarrierIntegral
  congr 1
  apply sum_congr rfl
  intro p _hp
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp only
    rw [carrier_fibre_cutoff_independent G B h a k hs _ f T U hT hU]

/-- Every finite retained coefficient integral is independent of the test
support cutoff, directly from the actual intrinsic filling statistic. -/
theorem carrier_coefficient_cutoff_independent {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
    (h a k:ℕ)(hs:Stable h (a+k))(n R j:ℕ)(f:ℝ→ℝ)(T U:ℝ)
    (hT:∀z,T < |z| → f z=0)(hU:∀z,U < |z| → f z=0) :
    actualCarrierCoefficient G A h a k hs n R j f T=actualCarrierCoefficient G A h a k hs n R j f U := by
  unfold actualCarrierCoefficient
  congr 1
  apply sum_congr rfl
  intro p _hp
  unfold actualPatternCoefficient edgeFibre
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp only
    rw [carrier_fibre_cutoff_independent G A.bordered h a k hs _ f T U hT hU]
end WP.V5.Spectral.RecordsProof
