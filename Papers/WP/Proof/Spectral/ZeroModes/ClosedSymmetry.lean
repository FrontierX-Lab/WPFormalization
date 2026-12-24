import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges

/-! Symmetry passes from the original compactly supported smooth graph to
its closure by continuity of the two scalar inner products. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Task2.CriticalMoving.ActualOperator
open WP.Geometry.HyperbolicModel PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original closed operator is symmetric by the proved compact-core
Green identity. Essential self-adjointness is not needed for this equality. -/
theorem laplacian_formal_adjoint_of_compact_core
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    (laplacian Γ hC).IsFormalAdjoint (laplacian Γ hC) := by
  intro u v
  have hu := (laplacian Γ hC).mem_graph u
  have hv := (laplacian Γ hC).mem_graph v
  rw [laplacian_graph Γ hC] at hu hv
  let p : H Γ × H Γ := (u, laplacian Γ hC u)
  have hleft (r : H Γ × H Γ) (hr : r ∈ compactCoreGraph Γ) :
      inner ℂ p.2 r.1 = inner ℂ p.1 r.2 := by
    apply closure_minimal (s := (compactCoreGraph Γ : Set (H Γ × H Γ)))
      (t := {s : H Γ × H Γ | inner ℂ s.2 r.1 = inner ℂ s.1 r.2}) ?_ ?_ hu
    · exact fun s hs => compactCoreGraph_green_symmetry Γ s r hs hr
    · exact isClosed_eq (continuous_snd.inner continuous_const)
        (continuous_fst.inner continuous_const)
  exact closure_minimal (s := (compactCoreGraph Γ : Set (H Γ × H Γ)))
    (t := {r : H Γ × H Γ | inner ℂ p.2 r.1 = inner ℂ p.1 r.2}) hleft
    (isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)) hv

end WP.V5.Task2.CriticalMoving.ActualOperator
