import Papers.WP.Proof.Spectral.ActualDualEnergy

/-! It suffices to bound the original dual score on the original compact
smooth graph core. Continuity extends the bound to the closed graph. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.DenseSpectral.ActualDualEnergy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))

set_option maxHeartbeats 650000 in
-- The goal unfolds the original closed graph and the dependent operator domain.
/-- The original dual energy is bounded by any closed bound on all of its
compact-core scores, without a finite-area hypothesis. -/
theorem actualDualEnergy_le_of_compactCore_score_le (f : H Γ) (M : ℝ≥0∞)
    (hM : ∀ p : compactCoreGraph Γ,
      ENNReal.ofReal (2 * (inner ℂ f p.val.2).re - (inner ℂ p.val.1 p.val.2).re) ≤ M) :
    energy Γ hG f ≤ M := by
  let score := fun p : H Γ × H Γ =>
    ENNReal.ofReal (2 * (inner ℂ f p.2).re - (inner ℂ p.1 p.2).re)
  have hs : Continuous score := by
    unfold score
    exact ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Complex.continuous_re.comp (continuous_const.inner continuous_snd)) |>.sub
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)))
  have hCore : (compactCoreGraph Γ : Set (H Γ × H Γ)) ⊆ {p | score p ≤ M} :=
    fun p hp => hM ⟨p,hp⟩
  have hGraph : ((laplacian Γ hG).graph : Set (H Γ × H Γ)) ⊆ {p | score p ≤ M} := by
    rw [laplacian_graph]
    change ((compactCoreGraph Γ).topologicalClosure : Set (H Γ × H Γ)) ⊆ _
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hCore (isClosed_le hs continuous_const)
  unfold energy
  apply iSup_le
  intro d
  have hd : ((d : H Γ), laplacian Γ hG d) ∈ (laplacian Γ hG).graph :=
    (laplacian Γ hG).mem_graph_iff.mpr ⟨d,rfl,rfl⟩
  exact hGraph hd

end WP.V5.Spectral.OriginalWeakForm
