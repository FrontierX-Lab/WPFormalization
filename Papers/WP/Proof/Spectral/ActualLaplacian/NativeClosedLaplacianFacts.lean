import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreGreen
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity

/-! Closedness, dense domain, symmetry, and positivity of the original compact-core Laplacian. -/

noncomputable section

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem compactGraph_le_laplacian_graph (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    compactCoreGraph Γ ≤ (laplacian Γ hC).graph := by
  rw [laplacian_graph]
  exact (compactCoreGraph Γ).le_topologicalClosure

theorem actual_laplacian_dense (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    Dense ((laplacian Γ hC).domain : Set (H Γ)) := by
  apply (compactCoreGraph_dense_proved Γ).mono
  rintro x ⟨p, hp, rfl⟩
  exact (laplacian Γ hC).mem_domain_iff.mpr
    ⟨p.2, compactGraph_le_laplacian_graph Γ hC hp⟩

theorem actual_laplacian_closed (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    (laplacian Γ hC).IsClosed := by
  change IsClosed (((laplacian Γ hC).graph : Submodule ℂ (H Γ × H Γ)) : Set (H Γ × H Γ))
  rw [laplacian_graph]
  exact isClosed_closure

theorem actual_laplacian_formal_symmetry
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    (laplacian Γ hC).IsFormalAdjoint (laplacian Γ hC) := by
  let A := laplacian Γ hC
  let G := compactCoreGraph Γ
  have hAG : (A.graph : Set (H Γ × H Γ)) = closure (G : Set (H Γ × H Γ)) := by
    rw [laplacian_graph]
    rfl
  have hTransfer (p q : H Γ × H Γ) (hp : p ∈ A.graph) (hq : q ∈ A.graph) :
      inner ℂ p.2 q.1 = inner ℂ p.1 q.2 := by
    have hOne (r : H Γ × H Γ) (hr : r ∈ G) : inner ℂ p.2 r.1 = inner ℂ p.1 r.2 := by
      let S := {x : H Γ × H Γ | inner ℂ x.2 r.1 = inner ℂ x.1 r.2}
      have hS : IsClosed S := isClosed_eq (continuous_snd.inner continuous_const)
        (continuous_fst.inner continuous_const)
      have hsub : (G : Set (H Γ × H Γ)) ⊆ S := fun x hx =>
        compactCoreGraph_green_symmetry Γ x r hx hr
      exact closure_minimal hsub hS (by rwa [← hAG])
    let S := {r : H Γ × H Γ | inner ℂ p.2 r.1 = inner ℂ p.1 r.2}
    have hS : IsClosed S := isClosed_eq (continuous_const.inner continuous_fst)
      (continuous_const.inner continuous_snd)
    exact closure_minimal hOne hS (by rwa [← hAG])
  intro u v
  exact hTransfer ((u : H Γ), A u) ((v : H Γ), A v) (A.mem_graph u) (A.mem_graph v)

theorem actual_laplacian_nonnegative (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    ∀ u : (laplacian Γ hC).domain,
      0 ≤ (inner ℂ (u : H Γ) (laplacian Γ hC u)).re := by
  let P := {p : H Γ × H Γ | 0 ≤ (inner ℂ p.1 p.2).re}
  have hP : IsClosed P :=
    isClosed_le continuous_const (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hCore : (compactCoreGraph Γ : Set (H Γ × H Γ)) ⊆ P :=
    fun p hp => compactCoreGraph_green_nonnegative Γ p hp
  intro u
  have hu := (laplacian Γ hC).mem_graph u
  rw [laplacian_graph Γ hC] at hu
  exact closure_minimal hCore hP hu

end WP.V5.Task2.CriticalMoving.ActualOperator
