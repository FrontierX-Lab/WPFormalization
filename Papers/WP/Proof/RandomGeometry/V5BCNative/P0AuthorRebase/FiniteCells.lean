import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Split
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.FiniteLaw

/-! Raw critical weights on strict angular cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

def unitTerm (θ : ℝ) (s : Shape) (A : FiniteTree → ℝ≥0∞) :=
  ENNReal.ofReal xiCrit ^ s.numLeaves * ∫⁻ x, A ⟨s,x⟩ ∂chamber false θ s

theorem integrate_finiteLaw {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (A : FiniteTree → ℝ≥0∞) (hA : Measurable A) :
    (∫⁻ x, A x ∂finiteLaw θ) = ∑' s, unitTerm θ s A := by
  have hp : 0 < Fcrit θ := by
    rw [← legacy_F]
    exact WP.V5.BC.criticalF_pos θ hθ
  rw [finiteLaw,criticalTreeMeasure,smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    one_smul,lintegral_sum_measure]
  apply tsum_congr
  intro s
  rw [lintegral_smul_measure,smul_eq_mul,
    lintegral_map hA (WP.V5.BC.measurable_sigma_inclusion s),unitTerm,chamber_actual]

theorem unitTerm_node {θ : ℝ} (hθ : θ ∈ Ico 0 Real.pi) (l r : Shape)
    (A : FiniteTree → ℝ≥0∞) (hA : Measurable A) :
    unitTerm θ (.node () l r) A = ∫⁻ z in sector θ Real.pi,
      unitTerm z.1 l (fun a => unitTerm z.2 r (fun b => A (joinTrees z a b))) := by
  unfold unitTerm
  rw [split_integral (red := false) hθ l r (fun x => A ⟨.node () l r,x⟩)
    (hA.comp (WP.V5.BC.measurable_sigma_inclusion _)),BinaryTree.numLeaves,pow_add]
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  refine lintegral_congr fun z => ?_
  rw [mul_assoc,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  rfl

end WP.V5.Brownian.BC.P0AuthorRebase
