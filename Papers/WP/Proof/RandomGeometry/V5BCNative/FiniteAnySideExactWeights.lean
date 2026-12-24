import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.Cells
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftShapeKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.FiniteRecipe

/-! The shape coefficient of the full finite recipe depends only on the
actual total leaf count. Marking cancels the associated-vertex factor,
leaving the original uniform boundary-slot weight. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.FiniteAnySidePriorProposal

open MeasureTheory Common VertexRoot OrdinaryOffspring
open scoped ENNReal BigOperators

theorem exact_patch_childShape_weight (p : PatchShape) (a : BlackPort p → Shape) :
    patchWeight p * ∏ j : BlackPort p, ordinaryHalfShapeCoefficient (a j) =
      ENNReal.ofReal (xiCrit ^ (redBit p + ∑ j, (a j).numLeaves) / ordinaryQ ^ 2) := by
  have hQ : 0 < ordinaryQ := NativeQ.ordinaryQ_pos
  have hX : 0 ≤ xiCrit := CoefficientRoot.criticalXi_native_pos.le
  let K := Fintype.card (BlackPort p)
  let f (j : BlackPort p) : ℕ := (a j).numLeaves
  have hK : blackPorts p = K := Nat.card_eq_fintype_card
  have hChild (i : BlackPort p) :
      ordinaryHalfShapeCoefficient (a i) = ENNReal.ofReal (xiCrit ^ f i / ordinaryQ) := by
    rw [ordinaryHalfShapeCoefficient,ENNReal.ofReal_div_of_pos hQ,ENNReal.ofReal_pow hX]
  have hProd : (∏ j : BlackPort p, ordinaryHalfShapeCoefficient (a j)) =
      ENNReal.ofReal (∏ j : BlackPort p, xiCrit ^ f j / ordinaryQ) := by
    simp_rw [hChild]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (pow_nonneg hX _) hQ.le)).symm
  rw [patchWeight,hProd,← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hX _) (zpow_nonneg hQ.le _))]
  congr 1
  change xiCrit ^ redBit p * ordinaryQ ^ ((blackPorts p : ℤ) - 2) *
      (∏ j : BlackPort p, xiCrit ^ f j / ordinaryQ) =
    xiCrit ^ (redBit p + ∑ j : BlackPort p, f j) / ordinaryQ ^ 2
  rw [hK,zpow_sub₀ hQ.ne',zpow_natCast,zpow_ofNat,Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum,Finset.prod_const,Finset.card_univ,pow_add]
  change xiCrit ^ redBit p * (ordinaryQ ^ K / ordinaryQ ^ 2) *
      (xiCrit ^ (∑ j : BlackPort p, f j) / ordinaryQ ^ K) =
    xiCrit ^ redBit p * xiCrit ^ (∑ j : BlackPort p, f j) / ordinaryQ ^ 2
  field_simp

theorem exact_forest_shape_weight (d : FiniteForestSeed) :
    patchWeight d.1 * ∏ j : BlackPort d.1, ordinaryHalfShapeCoefficient (d.2.2 j).1 =
      ENNReal.ofReal (xiCrit ^ forestLeafCount d / ordinaryQ ^ 2) :=
  exact_patch_childShape_weight d.1 (fun j => (d.2.2 j).1)

theorem exact_rootBias_uniformInterior (p : PatchShape) (hp : 0 < associatedCount p) :
    ENNReal.ofReal (rootBias p) • uniformInterior p =
      (VertexRoot.totalDegree p : ℝ≥0∞)⁻¹ • (Measure.count : Measure (InteriorIndex p)) := by
  have hdNat : 0 < VertexRoot.totalDegree p := (by decide : 0 < 2).trans_le (totalDegree_ge_two p)
  have hd : 0 < (VertexRoot.totalDegree p : ℝ) := by exact_mod_cast hdNat
  have hn : (associatedCount p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  rw [rootBias,uniformInterior,smul_smul,ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  congr 1
  rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),one_mul]

end WP.V5.Brownian.BC.FiniteAnySidePriorProposal
