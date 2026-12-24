import Papers.WP.Proof.Local.MarkedBlockModulus
import Papers.WP.Proof.Local.MarkedMeshUniform

/-! Count the blocks at every level using the actual marked word length. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def meshDepth (N : ℕ) := Nat.log 32 N

def blockCount (Q : ℝ) := ⌈32 * Q ^ 2⌉₊

theorem length_bound {K Q L : ℝ} {N : ℕ} {t : FiniteTree} (h : t ∈ validMesh K Q L N) :
    (ordinaryMarkedWordReadout t).length ≤ blockCount Q * 32 ^ meshDepth N := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.1.2.1 2
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at hs
  have hn : (N : ℝ) ≤ (32:ℝ) ^ (meshDepth N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 32) N).le
  have he := hs.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg Q))
  rw [pow_succ (32:ℝ), mul_comm _ 32, ← mul_assoc, mul_comm (Q ^ 2)] at he
  exact_mod_cast he.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))

theorem block_index_lt {K Q L : ℝ} {N e k d : ℕ} {t : FiniteTree}
    (h : t ∈ validMesh K Q L N) (hd : k + d = meshDepth N)
    (he : (e + 1) * 32 ^ d < (ordinaryMarkedWordReadout t).length) :
    e < blockCount Q * 32 ^ k := by
  have hh := he.trans_le (length_bound h)
  rw [← hd, pow_add, ← mul_assoc] at hh
  exact lt_of_le_of_lt (Nat.le_succ _) (Nat.lt_of_mul_lt_mul_right hh)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
