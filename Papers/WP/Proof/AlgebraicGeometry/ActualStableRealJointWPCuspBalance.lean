import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspPolydisk

/-! A sign-sensitive balance estimate for the differentiated cusp equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

theorem exp_balance {A B x y M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M)
    (h : 4 * Real.exp x * A - 4 * Real.exp y * B ≤ 0) :
    A - B ≤ M * ‖x - y‖ := by
  have hh : Real.exp x * A ≤ Real.exp y * B := by linarith
  have hc (u : ℝ) (hu : ‖u‖ ≤ M) : u * (y - x) ≤ M * ‖x - y‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs, norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  by_cases ha : 0 ≤ A
  · have hk : Real.exp (x - y) * A ≤ B := by
      rw [Real.exp_sub, div_mul_eq_mul_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm B])
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x - y)) ha
    linarith [hc A hA]
  by_cases hb : B ≤ 0
  · have hk : A ≤ Real.exp (y - x) * B := by
      rw [Real.exp_sub, div_mul_eq_mul_div]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm A])
    have ht := mul_le_mul_of_nonpos_right (Real.add_one_le_exp (y - x)) hb
    linarith [hc B hB]
  exact (sub_nonpos.mpr ((le_of_not_ge ha).trans (le_of_not_ge hb))).trans
    (mul_nonneg ((norm_nonneg _).trans hA) (norm_nonneg _))

theorem Limited.add (hu : Limited a s r u) (hv : Limited a s r v) :
    Limited a s r (u + v) := by
  obtain ⟨A, ha, hu⟩ := hu
  obtain ⟨B, hb, hv⟩ := hv
  refine ⟨_, add_nonneg ha hb, ?_⟩
  intro y hy z hz hn
  exact (norm_add_le _ _).trans (add_le_add (hu y hy z hz hn) (hv y hy z hz hn))

theorem Limited.mul (hu : Limited a s r u) (hv : Limited a s r v) :
    Limited a s r (u * v) := by
  obtain ⟨A, ha, hu⟩ := hu
  obtain ⟨B, hb, hv⟩ := hv
  refine ⟨_, mul_nonneg ha hb, ?_⟩
  intro y hy z hz hn
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hu y hy z hz hn) (hv y hy z hz hn) (norm_nonneg _) ha

theorem Varies.add (hu : Varies a s r u) (hv : Varies a s r v) :
    Varies a s r (u + v) := by
  obtain ⟨A, ha, hu⟩ := hu
  obtain ⟨B, hb, hv⟩ := hv
  refine ⟨_, add_nonneg ha hb, ?_⟩
  intro y hy w hw z hz hn
  simp only [Pi.add_apply, add_mul]
  rw [show u (y, z) + v (y, z) - (u (w, z) + v (w, z)) =
    u (y, z) - u (w, z) + (v (y, z) - v (w, z)) by ring]
  exact (norm_add_le _ _).trans (add_le_add (hu _ hy _ hw _ hz hn) (hv _ hy _ hw _ hz hn))

theorem Varies.mul (hu : Varies a s r u) (hv : Varies a s r v)
    (hu' : Limited a s r u) (hv' : Limited a s r v) :
    Varies a s r (u * v) := by
  obtain ⟨A, ha, hu⟩ := hu
  obtain ⟨B, hb, hv⟩ := hv
  obtain ⟨M, hm, hu'⟩ := hu'
  obtain ⟨N, hn, hv'⟩ := hv'
  refine ⟨_, add_nonneg (mul_nonneg hm hb) (mul_nonneg hn ha), ?_⟩
  intro y hy w hw z hz hz'
  simp only [Pi.mul_apply]
  rw [show u (y, z) * v (y, z) - u (w, z) * v (w, z) =
    u (y, z) * (v (y, z) - v (w, z)) + v (w, z) * (u (y, z) - u (w, z)) by ring,
    add_mul, mul_assoc, mul_assoc N]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add
    (mul_le_mul (hu' _ hy _ hz hz') (hv _ hy _ hw _ hz hz') (norm_nonneg _) hm)
    (mul_le_mul (hv' _ hw _ hz hz') (hu _ hy _ hw _ hz hz') (norm_nonneg _) hn)

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
