import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDouble
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiWeak

/-! Properness gives the matching traces of the reflected homeomorphism. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {H : ℂ → ℂ} {u : ↥𝔻₀ ≃ₜ ↥𝔻₀}
    (hu : ∀ z : ↥𝔻₀, H z.val = (u z).val) (h₀ : H 0 = 0)

theorem ray_turn (r θ : ℝ) : turn (ray r θ) = ray r⁻¹ θ := by
  have hu : (conj (unit θ))⁻¹ = unit θ := by
    rw [inv_eq_conj (by rw [norm_conj, unit, norm_exp_ofReal_mul_I]), conj_conj]
  rw [turn, ray, real_smul, map_mul, conj_ofReal, mul_inv, hu, ray, real_smul, ofReal_inv]

include hu in
theorem proper (θ : ℝ) :
    Tendsto (fun r => ‖H (ray r θ)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hr : ∀ᶠ r in 𝓝[<] (1 : ℝ), ray r θ ∈ 𝔻₀ := by
    filter_upwards [collar] with r h
    rw [mem_ball_zero_iff, ray_norm, abs_of_pos h.1]
    exact h.2.1
  refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => hr.mono
    (fun r h => (inside hu h).trans hs)⟩
  by_cases hneg : s < 0
  · exact Eventually.of_forall fun _ => hneg.trans_le (norm_nonneg _)
  let K := {z : ↥𝔻₀ | ‖z.val‖ ≤ s}
  have hk : IsCompact K := by
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' K = closedBall (0 : ℂ) s := by
      ext z
      rw [mem_closedBall, dist_zero_right]
      exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
        fun hw => ⟨⟨z, mem_ball_zero_iff.mpr (hw.trans_lt hs)⟩, hw, rfl⟩⟩
    rw [he]
    exact isCompact_closedBall _ _
  have hn : K.Nonempty := ⟨⟨0, mem_ball_self zero_lt_one⟩,
    show ‖(0 : ℂ)‖ ≤ s from by rw [norm_zero]; exact le_of_not_gt hneg⟩
  obtain ⟨w, _, hw⟩ := hk.exists_isMaxOn hn
    ((continuous_subtype_val.comp u.symm.continuous).norm.continuousOn)
  have h₁ : ‖(u.symm w).val‖ < 1 := mem_ball_zero_iff.mp (u.symm w).property
  filter_upwards [hr, collar, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₁)] with r h ht h₂
  by_contra! hc
  let p : ↥𝔻₀ := ⟨ray r θ, h⟩
  have hp : u p ∈ K := by
    change ‖(u p).val‖ ≤ s
    rw [← hu p]
    exact hc
  have he : ‖(u.symm (u p)).val‖ ≤ ‖(u.symm w).val‖ := hw hp
  rw [u.symm_apply_apply, show p.val = ray r θ from rfl, ray_norm, abs_of_pos ht.1] at he
  exact he.not_gt h₂

include hu h₀ in
theorem double_matches : Matches (double H) := by
  constructor
  · obtain ⟨C, hC⟩ := double_bound hu h₀ (one_lt_two : (1 : ℝ) < 2)
    refine ⟨C, ?_⟩
    filter_upwards [collar] with r hr
    intro θ
    exact ⟨hC _ (by rw [ray_norm, abs_of_pos hr.1]; exact (hr.2.1.trans one_lt_two).le)
      (by rw [ray_norm, abs_of_pos hr.1]; exact hr.2.1.ne),
      hC _ (by rw [ray_norm, abs_of_pos (inv_pos.mpr hr.1)]; exact hr.2.2.2.le)
      (by rw [ray_norm, abs_of_pos (inv_pos.mpr hr.1)]; exact hr.2.2.1.ne')⟩
  intro θ
  have ht := proper hu θ
  have hl := (((ht.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).norm).div ht one_ne_zero
  simp only [one_pow, sub_self, norm_zero, zero_div] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply hl.congr'
  filter_upwards [collar] with r hr
  rw [double, double, ite_eq_left (by rw [ray_norm, abs_of_pos hr.1]; exact hr.2.1),
    ite_eq_right (by rw [ray_norm, abs_of_pos (inv_pos.mpr hr.1)]; exact hr.2.2.1.not_gt),
    ray_turn, inv_inv]
  have hn := away hu h₀ (z := ray r⁻¹ θ)
    (by rw [ray_norm, abs_of_pos (inv_pos.mpr hr.1)]; exact hr.2.2.1)
  rw [ray_turn, inv_inv] at hn
  symm
  rw [Pi.div_apply, eq_div_iff (norm_ne_zero_iff.mpr hn)]
  conv_lhs => rhs; rw [← norm_conj]
  rw [← norm_mul,
    turn, sub_mul, inv_mul_cancel₀ ((map_ne_zero conj).mpr hn), mul_conj, normSq_eq_norm_sq,
    ← ofReal_one, ← ofReal_sub, norm_real]

end WP.Analysis.PlanarRegularity.Beltrami
