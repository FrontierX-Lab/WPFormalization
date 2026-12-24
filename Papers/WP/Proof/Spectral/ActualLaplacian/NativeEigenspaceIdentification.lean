import Papers.WP.Proof.Spectral.ActualLaplacian.EigenfunctionCompactTesting
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointEigenRepresentative
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeClosedLaplacianFacts

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.V5.Spectral.FunnelSmallSpectrumProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_closed_graph_eq_compact_adjoint
    (hC : GraphSingleValued (closedDifferentialGraph Γ))
    (hA : IsSelfAdjoint (laplacian Γ hC)) :
    (laplacian Γ hC).graph = (compactCoreGraph Γ).adjoint := by
  let A := laplacian Γ hC
  let G := compactCoreGraph Γ
  have hGraph : G.topologicalClosure = A.graph := by
    rw [laplacian_graph Γ hC]
    rfl
  have hAdj : G.adjoint = A.graph.adjoint := by
    ext p
    simp only [Submodule.mem_adjoint_iff]
    constructor
    · intro hp a b hab
      let F (q : H Γ × H Γ) : ℂ := inner ℂ q.2 p.1 - inner ℂ q.1 p.2
      have hF : Continuous F :=
        (continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const)
      have hSub : (G : Set (H Γ × H Γ)) ⊆ {q | F q = 0} := by
        rintro ⟨x, y⟩ hxy
        exact hp x y hxy
      have hClosed : IsClosed {q | F q = 0} := isClosed_eq hF continuous_const
      exact closure_minimal hSub hClosed (show (a, b) ∈ G.topologicalClosure by rwa [hGraph])
    · intro hp a b hab
      exact hp a b (by rw [← hGraph]; exact G.le_topologicalClosure hab)
  calc
    A.graph = A.adjoint.graph := by rw [LinearPMap.isSelfAdjoint_def.mp hA]
    _ = A.graph.adjoint := A.adjoint_graph_eq_graph_adjoint hA.dense_domain
    _ = G.adjoint := hAdj.symm

/-- The original smooth L² eigensections coincide with the spectral eigenspace
of the self-adjoint realization of the same original compact-core operator. -/
theorem native_eigenspace_eq_of_isSelfAdjoint
    (hC : GraphSingleValued (closedDifferentialGraph Γ))
    (hA : IsSelfAdjoint (laplacian Γ hC)) (eigenvalue : ℝ) :
    (eigenspace (laplacian Γ hC) eigenvalue : Set (H Γ)) = ActualPDE.eigenL2Vectors Γ eigenvalue := by
  let A := laplacian Γ hC
  have hG : A.graph = (compactCoreGraph Γ).adjoint := actual_closed_graph_eq_compact_adjoint Γ hC hA
  apply Subset.antisymm
  · intro f hf
    obtain ⟨hd, he⟩ := (mem_eigenspace_iff A eigenvalue f).mp hf
    have hPair : (f, (eigenvalue : ℂ) • f) ∈ A.graph := A.mem_graph_iff.mpr ⟨⟨f, hd⟩, rfl, he⟩
    rw [hG] at hPair
    obtain ⟨u, hu, hAe⟩ := actual_adjoint_eigenvector_has_smooth_section Γ f eigenvalue hPair
    refine ⟨u, hu, ?_⟩
    apply Lp.ext
    exact hu.1.2.coeFn_toLp.trans hAe
  · rintro _ ⟨u, hu, rfl⟩
    let f := hu.1.2.toLp u
    have hPair : (f, (eigenvalue : ℂ) • f) ∈ A.graph := by
      rw [hG, Submodule.mem_adjoint_iff]
      intro x y h
      exact sub_eq_zero.mpr (compact_test_eigenSection_pair Γ eigenvalue u hu (x, y) h)
    obtain ⟨v, hv, he⟩ := A.mem_graph_iff.mp hPair
    change (v : H Γ) = f at hv
    have hd : f ∈ A.domain := hv ▸ v.property
    exact (mem_eigenspace_iff A eigenvalue f).mpr ⟨hd, by
      rw [show (⟨f, hd⟩ : A.domain) = v from Subtype.ext hv.symm]
      exact he⟩

end WP.V5.Task2.CriticalMoving.ActualOperator
