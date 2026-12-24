import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.TreeTerm
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.SourceCone
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities

/-! The unique marked leaf carries the original trajectory without any prepended step. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

theorem markedTerm_nil (S : ClassicalSpineSource FixedCutProduct.halfType)
    {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) (A : Trajectory → ℝ≥0∞) (hA : Measurable A) :
    markedTerm S θ .nil A =
      ∫⁻ v, A v ∂(ENNReal.ofReal (H (Real.pi / 2)) •
        RootCone.sourceTrajectoryLaw FixedCutProduct.halfType S) := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  have hd : domain true θ .nil = univ := by
    apply eq_univ_of_forall
    intro x
    exact show 0 ≤ 2 * θ ∧ 2 * θ < Real.pi from
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hc : chamber true θ .nil univ = 1 := by
    rw [chamber, hd, Measure.restrict_univ]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ)))) univ = 1
    rw [Measure.pi_univ]
    simp
  have hl : Fintype.card (LeafNodeIndex .nil) = 1 := by
    rw [← Nat.card_eq_fintype_card, leafNodeIndex_card]
    rfl
  rw [markedTerm, RootCone.sourceTrajectoryLaw, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hA measurable_subtype_coe]
  simp only [assemble_nil, lintegral_const, measure_univ, hc, mul_one, Finset.sum_const,
    Finset.card_univ, hl, one_smul, BinaryTree.numLeaves, pow_one]
  rw [← mul_assoc, ENNReal.div_mul_cancel
    (ENNReal.ofReal_pos.mpr ordinaryQ_pos).ne' ENNReal.ofReal_ne_top]

end WP.V5.Brownian.BC.P0AuthorRebase
