import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeSymmetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeQuinticDegree

/-! The symmetric node pairing recovers all sixteen weighted residuals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open ComplexEtale ComplexEtale.Pieces Clutch

private theorem stable : 2 < 2 * 3 + (0 + 2) := by decide
local instance : CommRing (Carrier stable) := ring stable
local instance : Algebra ℝ (Carrier stable) := algebra stable
local notation "P" => marked stable 0
local notation "Q" => marked stable 1

private theorem combine {A : Type} [AddCommMonoid A] [Module ℝ A] (p : ℕ → ℕ → A) :
    (∑ i ∈ Finset.range 9, (Todd.node i (8-i) : ℝ) • p i (8-i)) =
      (Todd.line 10 : ℝ) • (∑ i ∈ Finset.range 9, ((-1 : ℝ) ^ i) • p i (8-i)) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Todd.node_eight i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),smul_smul]
  push_cast
  rw [mul_comm]

theorem todd_node_class :
    (∑ i ∈ Finset.range 9, (Todd.node i (8-i) : ℝ) • loopPowers i (8-i)) =
      (Todd.line 10 : ℝ) • symmetricEight (P + Q) (P * Q) := by
  rw [← loop_symmetric]
  exact combine loopPowers

theorem loop_weighted {N : ℕ} (U : (domains stable).FiniteCover N) :
    Quintic.weightedResidual =
      3 / 5 * Loop.pairing stable U (symmetricEight (P + Q) (P * Q)) := by
  rw [loop_pair_symmetric,Quintic.weighted_degree]
  ring

theorem loop_four_four {N : ℕ} (U : (domains stable).FiniteCover N) :
    Loop.pairing stable U (symmetricEight (P + Q) (P * Q)) = 0 ↔ FourFour := by
  rw [loop_pair_symmetric,mul_eq_zero,or_iff_right (by norm_num),degree_iff_four_four]

theorem from_five_loop {N : ℕ} (U : (domains stable).FiniteCover N) :
    Quartic.FromFive ↔ Loop.pairing stable U (symmetricEight (P + Q) (P * Q)) = 0 ∧
      Quintic.NineRemaining ∧ Quintic.Separated := by
  rw [loop_four_four,← degree_iff_four_four,Quintic.from_five_iff_degree]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
