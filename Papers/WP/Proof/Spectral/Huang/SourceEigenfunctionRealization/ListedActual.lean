import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.SourceVector
import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.ClassicalRegularity
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.SourceEigenfunctionRealization
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

/-- Actual smooth PDE solutions enter the SAME closed operator's domain.
Both the operator value and the complete closed-graph pair are retained. -/
theorem actual_section_closed_domain (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ][IsCancelSMul Γ ℍ]
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (ell:ℝ)(f:ActualPDE.Surface Γ→ℂ)(hf:ActualPDE.IsEigenSection Γ ell f) :
    ∃hu:hf.1.2.toLp f∈(ActualOperator.laplacian Γ hG).domain,
      ActualOperator.laplacian Γ hG ⟨hf.1.2.toLp f,hu⟩=(ell:ℂ)•hf.1.2.toLp f ∧
      (hf.1.2.toLp f,(ell:ℂ)•hf.1.2.toLp f)∈ActualOperator.closedDifferentialGraph Γ := by
  have hm:hf.1.2.toLp f∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) ell:=by
    exact (Set.ext_iff.mp (ActualOperator.eigenspace_carrier_eq_pde Γ hG ell) _).mpr ⟨f,hf,rfl⟩
  obtain ⟨hu,hv⟩:= (FunnelSmallSpectrumProof.mem_eigenspace_iff _ _ _).mp hm
  refine ⟨hu,hv,?_⟩
  rw [←ActualOperator.laplacian_graph Γ hG,←hv]
  exact (ActualOperator.laplacian Γ hG).mem_graph ⟨hf.1.2.toLp f,hu⟩

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
  (W:ClassicalWPSource B)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
include RH

/-- The ordinary local C2-to-C-infinity theorem is applied to the genuine
inverse source pullback. Whole area, L2 normalization, zero mean and the
nonzero actual vector are internally supplied from the SAME source eigenstate. -/
theorem listed_source_eigenfunction_actual_section
    (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))(j:ℕ)(ell:ℝ)
    (he:S.positiveEigenvalue X j=some ell) :
    let l:=sourceLift W g n hs X
    let f:=actualRepresentative (A.ambient.model g n X).surface (A.complete_domain g n X)
      (B.regularity g n hs X) l (RH.eigenfunction g n X j)
    ∃hf:ActualPDE.IsEigenSection l.group ell f,
      (∫p,f p ∂ActualPDE.surfaceArea l.group)=0 ∧
      (∫p,star (f p)*f p ∂ActualPDE.surfaceArea l.group)=1 ∧ hf.1.2.toLp f≠0 := by
  dsimp only
  obtain ⟨hf,hc2,hpde,hm,hn,hne⟩:=listed_source_eigenfunction_actual_data A B W S RH g n hs X j ell he
  have hcSmooth:=WP.V5.Stage1.C2EigenfunctionProposal.actual_c2_eigenfunction_local_smoothness
    (sourceLift W g n hs X).group ell _ hc2 hpde
  exact ⟨⟨⟨hcSmooth,hf⟩,hpde⟩,hm,hn,hne⟩

/-- Every listed source mode is an eigenvalue of the actual closed Laplacian,
with the original multiplicity domain rather than an arbitrary eigenvalue map. -/
theorem listed_source_eigenfunction_actual_eigenvalue
    (hG:SourceGraphCertificates W)(g n:ℕ)(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(j:ℕ)(ell:ℝ)(he:S.positiveEigenvalue X j=some ell) :
    PartialSpectral.IsEigenvalue
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hG g n hs X)) ell := by
  obtain ⟨hf,_hm,_hn,hne⟩:=listed_source_eigenfunction_actual_section A B W S RH g n hs X j ell he
  intro hz
  apply hne
  have hm:hf.1.2.toLp _∈PartialSpectral.eigenspace
      (ActualOperator.laplacian (sourceLift W g n hs X).group (hG g n hs X)) ell:=by
    exact (Set.ext_iff.mp (ActualOperator.eigenspace_carrier_eq_pde
      (sourceLift W g n hs X).group (hG g n hs X) ell) _).mpr ⟨_,hf,rfl⟩
  simpa only [hz,Submodule.mem_bot] using hm

/-- The positive-cusp hypothesis supplies genuine noncompactness, on the same
operator, before using the finite-area capped-PDE dictionary. Closed surfaces
are not silently capped at one quarter. -/
theorem actual_gap_le_listed_source_eigenvalue
    (hG:SourceGraphCertificates W)(g n:ℕ)(hs:WP.Stable g n)(hn:0<n)
    (X:G.Moduli g n (fun _=>0))(j:ℕ)(ell:ℝ)
    (he:S.positiveEigenvalue X j=some ell)(hell:ell<1/4) :
    actualGapVariable (literalFamily W hG g n hs) X≤ell := by
  have hnc:=WP.V5.Stage1.ActualSourceNoncompact.actual_source_cusp_not_compact W g n hs X hn
  change ActualOperator.spectralGap (sourceLift W g n hs X).group (hG g n hs X)≤ell
  rw [(ActualOperator.finite_area_noncompact_gap _ _ hnc).1]
  apply csInf_le
  · refine ⟨0,?_⟩
    intro a ha
    rcases ha with ha|ha
    · have heq:a=1/4:=ha
      rw [heq]
      norm_num
    · exact ha.1.le
  · apply Or.inr
    refine ⟨S.positive X j ell he,hell,?_⟩
    obtain ⟨hf,_hm,_hn,hne⟩:=listed_source_eigenfunction_actual_section A B W S RH g n hs X j ell he
    exact ⟨hf.1.2.toLp _,⟨_,hf,rfl⟩,hne⟩

end WP.V5.Spectral.SourceEigenfunctionRealization
