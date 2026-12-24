import Papers.WP.Proof.Local.MarkedPairScale

/-! Convert the arm tail into the spatial mesh normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder


def pairConstant (L : ℝ) := 2 * Real.exp (2 ^ (24:ℕ) * armBudget L) * 2 ^ (24:ℕ)

theorem pairConstant_pos (L : ℝ) : 0 < pairConstant L := by
  unfold pairConstant
  positivity

theorem mesh_rate (L : ℝ) (k : ℕ) {v : ℝ} (hv : 0 < v) :
    2 * armRate L (v / Real.sqrt ((1/2:ℝ)^k) / 2) =
      ENNReal.ofReal (pairConstant L * (1/2:ℝ)^(12*k) / v^24) := by
  have hp : 0 < Real.sqrt ((1/2:ℝ)^k) := by positivity
  have hpow : (Real.sqrt ((1/2:ℝ)^k)) ^ (24:ℕ) = (1/2:ℝ)^(12*k) := by
    rw [show 24 = 2 * 12 by decide,pow_mul,Real.sq_sqrt (by positivity),← pow_mul,mul_comm k]
  rw [armRate,← ENNReal.ofReal_div_of_pos (by positivity),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [div_pow,div_pow,hpow,pairConstant]
  ring_nf
  rw [inv_inv]

theorem mesh_threshold {N k : ℕ} (hk : 32 ^ k ≤ N) (v y : ℝ)
    (h : v ≤ |(N : ℝ) ^ (-(1 / 4 : ℝ)) * y|) :
    v / Real.sqrt ((1/2:ℝ)^k) ≤ |(meshRadius N k)⁻¹ * y| := by
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hk
  have he : meshRadius N k = (N:ℝ)^((1:ℝ)/4) * Real.sqrt ((1/2:ℝ)^k) := by
    rw [meshRadius,Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow (Real.sqrt N),
      Real.sqrt_eq_rpow (N:ℝ),← Real.rpow_mul (by positivity)]
    norm_num
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (_ * Real.sqrt ((1 / 2:ℝ)^k))⁻¹)]
  rw [abs_mul,Real.rpow_neg (by positivity),abs_of_pos (by positivity :
    0 < ((N:ℝ)^((1:ℝ)/4))⁻¹)] at h
  refine (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
  field_simp
  exact le_rfl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
