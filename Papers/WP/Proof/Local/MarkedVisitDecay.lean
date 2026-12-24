import Papers.WP.Proof.Local.MarkedVisitAngles

/-! Uniform bounds for the elapsed physical time and label change inside a patch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def visitJump (N : ℕ) := 2 * (2 * Real.log (Real.pi / (2 * visitCut N)))

theorem visitJump_pos_le {N : ℕ} (hn : 0 < N) :
    0 ≤ visitJump N ∧ visitJump N ≤ 1280 * scaleRoot N := by
  have he : Real.pi / (2 * visitCut N) = (N : ℝ)^5 := by
    unfold visitCut
    field_simp
  have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have h₂ : 0 ≤ scaleRoot N := by unfold scaleRoot; positivity
  rw [visitJump,he]
  refine ⟨mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (Real.log_nonneg (one_le_pow₀ h₁))),?_⟩
  rw [Real.log_pow, ← scaleRoot_size N, Real.log_pow]
  push_cast
  linarith [Real.log_le_self h₂]

theorem patchRadius_le {N : ℕ} (ha : 1 ≤ scaleRoot N) :
    0 ≤ patchRadius N ∧ patchRadius N ≤ 10 * scaleRoot N ^ 8 := by
  have h := one_le_pow₀ ha (n := 8)
  unfold patchRadius
  exact ⟨by positivity,by linarith⟩

theorem visitDecay (v r : ℝ) (hv : 0 < v) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 / 4 : ℝ)) * (patchRadius N * visitJump N) ≤ v ∧
      patchRadius N / (N : ℝ) ≤ r := by
  have h₁ : Tendsto (fun N => 12800 / (scaleRoot N)^7) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 7 ≠ 0) |>.comp scaleRoot_limit)
  have h₂ : Tendsto (fun N => 10 / (scaleRoot N)^56) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 56 ≠ 0) |>.comp scaleRoot_limit)
  filter_upwards [eventually_gt_atTop 0,scaleRoot_limit.eventually_ge_atTop 1,
    h₁.eventually (gt_mem_nhds hv),h₂.eventually (gt_mem_nhds hr)] with N hn ha hb hc
  have he : 0 < scaleRoot N := zero_lt_one.trans_le ha
  obtain ⟨h₃,h₄⟩ := visitJump_pos_le hn
  obtain ⟨_,h₅⟩ := patchRadius_le ha
  constructor
  · refine le_trans ?_ hb.le
    rw [Real.rpow_neg (by positivity), ← scaleRoot_space]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₅ h₄ h₃ (by positivity))
      (by positivity)).trans ?_
    exact le_of_eq (by field_simp; ring)
  refine (div_le_div_of_nonneg_right h₅ (Nat.cast_nonneg N)).trans (le_trans ?_ hc.le)
  rw [← scaleRoot_size]
  exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
