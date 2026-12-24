import Papers.WP.Proof.Spectral.Funnel.SchulzeFactors.Dimension
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.SchulzeTargets
import Papers.WP.Proof.Spectral.ModelSpectrum.SourceFunnelSpectrumFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.SchulzeFactors
open WP WP.External WP.V5.Spectral
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.SchulzeProposal
open WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

lemma source_three_phantom_factor (s:ℝ) (hs:0<s) (z:ℂ) :
    sourceThreePhantomFactor s z=waistFactor s z := by
  norm_num [sourceThreePhantomFactor,phantomLengths,sourceEdgeFactor,
    Fin.prod_univ_succ,ne_of_gt hs]

section Slices
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
include D


/-- SAME actual full small spectrum, retaining zero in the definition and
then excluding it by the proved positive ground state, not by truncation. -/
theorem actual_small_spectrum_set_of_slices (F:ActualFunnelFamily) (s:Waist) :
    let := F.discrete s
    let := F.free s
    let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
    {t:ℝ | PartialSpectral.IsEigenvalue Op t ∧ t<1/4}={modelEnergy s.val} := by
  let := F.discrete s
  let := F.free s
  obtain ⟨hE,hb,he,_hm,honly,_hmeasure⟩ := source_all_funnel_spectra D F (by decide) s
  rw [hE] at hb he honly
  ext t
  constructor
  · intro ht
    exact (honly t ht.2.le).mp ht.1
  · intro ht
    have ht' : t=modelEnergy s.val := ht
    rw [ht']
    exact ⟨he,hb.2⟩

/-- Actual full complex eigenspace dimension, derived from the proved full
multiplicity, not a list-size or simple-root convention. -/
theorem actual_ground_finrank_of_slices (F:ActualFunnelFamily) (s:Waist) :
    let := F.discrete s
    let := F.free s
    Module.finrank ℂ (PartialSpectral.eigenspace
      (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)) (modelEnergy s.val))=1 := by
  let := F.discrete s
  let := F.free s
  obtain ⟨hE,_hb,he,hm,_honly,_hmeasure⟩ := source_all_funnel_spectra D F (by decide) s
  rw [hE] at he hm
  exact finrank_eq_one_of_extended_dimension _ he hm.le

/-- Finiteness and finite-dimensionality are also derived from the SAME
actual spectrum, so the source finite product has no totalization loophole. -/
theorem actual_small_spectrum_finite_of_slices (F:ActualFunnelFamily) :
    actualSmallSpectrumFinite F := by
  intro s
  let := F.discrete s
  let := F.free s
  let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
  have hset := actual_small_spectrum_set_of_slices D F s
  refine ⟨?_,?_⟩
  · change Set.Finite {t:ℝ | PartialSpectral.IsEigenvalue Op t ∧ t<1/4}
    rw [hset]
    exact Set.finite_singleton _
  · intro t he ht
    have hmem:t∈({modelEnergy s.val}:Set ℝ) := by
      rw [←hset]
      exact ⟨he,ht⟩
    have ht':t=modelEnergy s.val := hmem
    subst t
    exact Module.finite_of_finrank_eq_succ (actual_ground_finrank_of_slices D F s)

/-- Literal finite-product identification required BEFORE the source uniform
Schulze bound can be applied to the paper's beta-polynomial. -/
theorem actual_small_spectral_polynomial_of_slices (F:ActualFunnelFamily) (s:Waist) (z:ℂ) :
    actualSmallSpectralPolynomial F s z=spectralFactor s.val z := by
  classical
  let := F.discrete s
  let := F.free s
  let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
  have hset := actual_small_spectrum_set_of_slices D F s
  have hdim := actual_ground_finrank_of_slices D F s
  change Module.finrank ℂ (PartialSpectral.eigenspace Op (modelEnergy s.val))=1 at hdim
  unfold actualSmallSpectralPolynomial
  have heq (t:ℝ) : (PartialSpectral.IsEigenvalue Op t ∧ t<1/4) ↔ t=modelEnergy s.val := by
    change t∈{t:ℝ | PartialSpectral.IsEigenvalue Op t ∧ t<1/4} ↔ _
    rw [hset]
    rfl
  change (∏ᶠ t:ℝ,if PartialSpectral.IsEigenvalue Op t ∧ t<1/4 then
    ((t:ℂ)-z*(1-z))^Module.finrank ℂ (PartialSpectral.eigenspace Op t) else 1)=_
  simp_rw [heq]
  rw [finprod_eq_single _ (modelEnergy s.val) (by
    intro t ht
    simp only [ht,ite_false])]
  simp only [ite_true,hdim,pow_one,spectralFactor]

end Slices

section Compatibility
variable {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
  (H:HyperbolicCurveGeometry.{u,v,w} G) (A:HuangCarrierGeometry G H)
  (Bsrc:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc:ClassicalWPSource Bsrc) (Dsrc:ClassicalBorderedWPSource Wsrc A.bordered)
include G H A Bsrc Wsrc Dsrc

theorem actual_small_spectrum_set (F:ActualFunnelFamily) (s:Waist) :
    let := F.discrete s
    let := F.free s
    let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
    {t:ℝ | PartialSpectral.IsEigenvalue Op t ∧ t<1/4}={modelEnergy s.val} :=
  actual_small_spectrum_set_of_slices Dsrc.slices F s

theorem actual_ground_finrank (F:ActualFunnelFamily) (s:Waist) :
    let := F.discrete s
    let := F.free s
    Module.finrank ℂ (PartialSpectral.eigenspace
      (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)) (modelEnergy s.val))=1 :=
  actual_ground_finrank_of_slices Dsrc.slices F s

theorem actual_small_spectrum_finite (F:ActualFunnelFamily) :
    actualSmallSpectrumFinite F :=
  actual_small_spectrum_finite_of_slices Dsrc.slices F

theorem actual_small_spectral_polynomial (F:ActualFunnelFamily) (s:Waist) (z:ℂ) :
    actualSmallSpectralPolynomial F s z=spectralFactor s.val z :=
  actual_small_spectral_polynomial_of_slices Dsrc.slices F s z

end Compatibility

end WP.V5.Spectral.SchulzeFactors
