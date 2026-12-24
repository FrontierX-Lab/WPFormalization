import Papers.WP.Proof.Local.MarkedGapArity
import Papers.WP.Proof.Local.MarkedRankMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityMeshModulus

/-! Compare the arity values between two ranks in either direction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem time_between {w : Word} {i j q : ℕ} (hi : i < w.length) (hj : j < w.length)
    (h₁ : min i j ≤ q) (h₂ : q ≤ max i j) :
    |(rankTime w i : ℝ) - rankTime w q| ≤ |(rankTime w i : ℝ) - rankTime w j| := by
  rcases le_total i j with h|h
  · rw [min_eq_left h] at h₁
    rw [max_eq_right h] at h₂
    have h₃ : (rankTime w i : ℝ) ≤ rankTime w q := rankTime_le _ _ h₁ (h₂.trans hj.le)
    have h₄ : (rankTime w q : ℝ) ≤ rankTime w j := rankTime_le _ _ h₂ hj.le
    rw [abs_of_nonpos (sub_nonpos.mpr h₃),abs_of_nonpos (sub_nonpos.mpr (h₃.trans h₄))]
    linarith
  rw [min_eq_right h] at h₁
  rw [max_eq_left h] at h₂
  have h₃ : (rankTime w j : ℝ) ≤ rankTime w q := rankTime_le _ _ h₁ (h₂.trans hi.le)
  have h₄ : (rankTime w q : ℝ) ≤ rankTime w i := rankTime_le _ _ h₂ hi.le
  rw [abs_of_nonneg (sub_nonneg.mpr h₄),abs_of_nonneg (sub_nonneg.mpr (h₃.trans h₄))]
  linarith

def closeRanks (w : Word) (k i j : ℕ) : Prop :=
  |(rankTime w i : ℝ) - rankTime w j| ≤ (1/32:ℝ)^k

theorem closeRanks.symm {w : Word} {k i j : ℕ} (h : closeRanks w k i j) :
    closeRanks w k j i := (abs_sub_comm _ _).le.trans h

theorem arity_span {t : FiniteTree} {i j k : ℕ} (hi : i < (ordinaryMarkedWordReadout t).length)
    (hj : j < (ordinaryMarkedWordReadout t).length)
    (h : closeRanks (ordinaryMarkedWordReadout t) k i j)
    {L : ℝ} (hL : 0 ≤ L) (hf : originalOrdinaryTreeArityPath t ∈ actualMarkedArityMeshBounded L) :
    grid t i - gridMinimum t i j ≤
      Real.sqrt (ordinaryMarkedWordReadout t).length * (65 * L * (1/2:ℝ)^k) := by
  apply grid_oscillation
  intro q h₁ h₂
  unfold grid
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (actualMarkedArityMesh_modulus hf hL k _ _ ((time_between hi hj h₁ h₂).trans h))
    (Real.sqrt_nonneg _)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
