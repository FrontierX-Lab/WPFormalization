import Papers.WP.Proof.Local.MarkedPairGood

/-! The spatial scale dominates the prefix deviation up to the leaf mesh. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def meshRadius (N k : ℕ) := Real.sqrt (Real.sqrt N * (1/2 : ℝ)^k)

theorem meshRadius_sq (N k : ℕ) :
    meshRadius N k ^ 2 = Real.sqrt N * (1/2 : ℝ)^k := Real.sq_sqrt (by positivity)

theorem mesh_slack {N k : ℕ} (hk : 32 ^ k ≤ N) :
    (N : ℝ) ^ ((9:ℝ)/32) ≤ meshRadius N k ^ 2 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast one_le_pow₀ (by decide : 1 ≤ (32:ℕ)) |>.trans hk
  have h : (2:ℝ)^k ≤ (N:ℝ)^((1:ℝ)/5) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/5 * ((5:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one,← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^5 = 32 by norm_num]
    exact_mod_cast hk
  rw [meshRadius_sq,one_div_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity),Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

theorem meshRadius_one_le {N k : ℕ} (hk : 32 ^ k ≤ N) : 1 ≤ meshRadius N k := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast one_le_pow₀ (by decide : 1 ≤ (32:ℕ)) |>.trans hk
  have h := (Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 9/32)).trans (mesh_slack hk)
  exact (pow_le_pow_iff_left₀ zero_le_one (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)).mp
    (by rw [one_pow]; exact h)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
