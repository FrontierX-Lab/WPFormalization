import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.ActualLaplacian.EigenfunctionCompactTesting
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

/-! Smooth square-integrable PDE sections belong to the actual closed
operator eigenspace by compact testing and the genuine maximal graph. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory InnerProductSpace
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator
open PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Stage1.CriticalTrials
open WP.V5.Spectral.FunnelSmallSpectrumProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Compact tests put the smooth PDE section in the maximal graph.
The registered self-adjoint realization identifies that graph with the
actual closed Laplacian on this complete surface. -/
theorem pde_eigenL2Vectors_subset_eigenspace
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) (lam : ℝ) :
    ActualPDE.eigenL2Vectors Γ lam ⊆ (eigenspace (laplacian Γ hC) lam : Set (H Γ)) := by
  rintro _ ⟨u,hu,rfl⟩
  let f := hu.1.2.toLp u
  let h0 := compactCoreGraph_singleValued Γ
  let A := laplacian Γ hC
  let T := minimalLaplacian Γ h0
  have hTA : A = T.adjoint := laplacian_eq_maximal Γ h0 hC
  have hTg : T.graph = compactCoreGraph Γ := operatorFromGraph_graph _ h0
  have hTd : Dense (T.domain : Set (H Γ)) := compactCoreGraph_dense Γ
  have hG : (f,(lam:ℂ) • f) ∈ A.graph := by
    rw [hTA,LinearPMap.adjoint_graph_eq_graph_adjoint hTd,hTg,Submodule.mem_adjoint_iff]
    intro x y h
    exact sub_eq_zero.mpr (compact_test_eigenSection_pair Γ lam u hu (x,y) h)
  obtain ⟨v,hv,hValue⟩ := A.mem_graph_iff.mp hG
  change (v : H Γ) = f at hv
  have hdom : f ∈ A.domain := hv ▸ v.property
  exact (mem_eigenspace_iff A lam f).mpr ⟨hdom,by
    rw [show (⟨f,hdom⟩ : A.domain) = v from Subtype.ext hv.symm]
    exact hValue⟩

end WP.V5.Task2.CriticalMoving.ActualOperator
