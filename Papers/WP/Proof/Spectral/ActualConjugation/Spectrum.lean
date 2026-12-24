import Papers.WP.Proof.Spectral.ActualConjugation.Graph
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualConjugation
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every real-energy eigenspace of the SAME literal closed operator is
conjugation-stable, with original domain membership retained. -/
theorem actual_eigenspace_conjugate
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (lam:ℝ) (u:ActualPDE.L2Space Γ)
    (hu:u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) lam) :
    actualConjugate Γ u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) lam := by
  obtain ⟨hud,hAu⟩:=(mem_eigenspace_iff (ActualOperator.laplacian Γ hG) lam u).mp hu
  have hp:(u,(lam:ℂ) • u)∈ActualOperator.closedDifferentialGraph Γ := by
    rw [←ActualOperator.laplacian_graph Γ hG]
    exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨u,hud⟩,rfl,hAu⟩
  have hc:=closedDifferentialGraph_conjugate Γ (u,(lam:ℂ) • u) hp
  change (actualConjugate Γ u,actualConjugate Γ ((lam:ℂ) • u))∈ActualOperator.closedDifferentialGraph Γ at hc
  rw [actualConjugate_complex_smul] at hc
  have hr:star (lam:ℂ)=(lam:ℂ) := by simp only [Complex.star_def,Complex.conj_ofReal]
  rw [hr,←ActualOperator.laplacian_graph Γ hG] at hc
  obtain ⟨v,hv,hAv⟩:=(LinearPMap.mem_graph_iff _).mp hc
  have hv':(v:ActualPDE.L2Space Γ)=actualConjugate Γ u:=hv
  have hdom:actualConjugate Γ u∈(ActualOperator.laplacian Γ hG).domain := by
    rw [←hv']
    exact v.property
  apply (mem_eigenspace_iff _ _ _).mpr
  refine ⟨hdom,?_⟩
  have he:v=⟨actualConjugate Γ u,hdom⟩:=Subtype.ext hv'
  simpa only [he] using hAv

/-- Arbitrary real-energy ranges, including zero, preserve the actual
conjugation on their FULL complex spectral span. In particular the low
space PLUS constant mode is not replaced by unrelated Re/Im vectors. -/
theorem actual_spectral_span_conjugate
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (E:Set ℝ) (u:ActualPDE.L2Space Γ)
    (hu:u∈Submodule.span ℂ (⋃lam∈E,
      (PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) lam:Set (ActualPDE.L2Space Γ)))) :
    actualConjugate Γ u∈Submodule.span ℂ (⋃lam∈E,
      (PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) lam:Set (ActualPDE.L2Space Γ))) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨lam,hE,hu⟩:=Set.mem_iUnion₂.mp hu
    exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨lam,hE,actual_eigenspace_conjugate Γ hG lam u hu⟩)
  | zero => simpa only [map_zero] using (Submodule.span ℂ _).zero_mem
  | add u v hu hv ihu ihv => simpa only [map_add] using (Submodule.span ℂ _).add_mem ihu ihv
  | smul c u hu ihu =>
    rw [actualConjugate_complex_smul]
    exact (Submodule.span ℂ _).smul_mem (star c) ihu
end WP.V5.Spectral.ActualConjugation
