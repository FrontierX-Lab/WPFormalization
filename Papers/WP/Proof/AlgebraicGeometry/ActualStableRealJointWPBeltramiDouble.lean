import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiJacobian

/-! Inversion across the circle doubles a pointed homeomorphism of the open unit disc. -/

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

def turn (z : ℂ) : ℂ := (conj z)⁻¹
def double (H : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ < 1 then H z else turn (H (turn z))

theorem norm_turn (z : ℂ) : ‖turn z‖ = ‖z‖⁻¹ := by simp [turn]
theorem turn_turn (z : ℂ) : turn (turn z) = z := by simp [turn]
theorem turn_small {z : ℂ} (hz : 1 < ‖z‖) : turn z ∈ 𝔻₀ :=
  mem_ball_zero_iff.mpr (by rw [norm_turn]; exact inv_lt_one_of_one_lt₀ hz)

include hu in
theorem inside {z : ℂ} (hz : z ∈ 𝔻₀) : ‖H z‖ < 1 := by
  rw [show H z = _ from hu ⟨z, hz⟩]
  exact mem_ball_zero_iff.mp (u ⟨z, hz⟩).property

include hu in
theorem univalent : InjOn H 𝔻₀ := by
  intro x hx y hy he
  exact congrArg Subtype.val (u.injective
    (Subtype.ext ((hu ⟨x, hx⟩).symm.trans (he.trans (hu ⟨y, hy⟩)))))

include hu h₀ in
theorem away {z : ℂ} (hz : 1 < ‖z‖) : H (turn z) ≠ 0 := by
  intro h
  have he := univalent hu (turn_small hz) (mem_ball_self zero_lt_one) (h.trans h₀.symm)
  have hm := (turn_turn z).symm.trans (congrArg turn he)
  rw [show turn 0 = 0 by simp [turn]] at hm
  norm_num [hm] at hz

include hu h₀ in
theorem exterior {z : ℂ} (hz : 1 < ‖z‖) : 1 < ‖double H z‖ := by
  rw [double, ite_eq_right hz.not_gt, norm_turn]
  exact (one_lt_inv₀ (norm_pos_iff.mpr (away hu h₀ hz))).mpr (inside hu (turn_small hz))

include hu h₀ in
theorem double_inj : InjOn (double H) {z | ‖z‖ ≠ 1} := by
  intro x hx y hy he
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · rw [double, double, ite_eq_left h, ite_eq_left k] at he
    exact univalent hu (mem_ball_zero_iff.mpr h) (mem_ball_zero_iff.mpr k) he
  · have ht := exterior hu h₀ k
    rw [← he, double, ite_eq_left h] at ht
    exact (ht.not_gt (inside hu (mem_ball_zero_iff.mpr h))).elim
  · have ht := exterior hu h₀ h
    rw [he, double, ite_eq_left k] at ht
    exact (ht.not_gt (inside hu (mem_ball_zero_iff.mpr k))).elim
  · rw [double, double, ite_eq_right h.not_gt, ite_eq_right k.not_gt] at he
    have ht : Function.Injective turn := Function.LeftInverse.injective turn_turn
    exact ht (univalent hu (turn_small h) (turn_small k) (ht he))

include hu h₀ in
theorem double_bound {R : ℝ} (hR : 1 < R) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ‖z‖ ≠ 1 → ‖double H z‖ ≤ C := by
  let p : ↥𝔻₀ := ⟨0, mem_ball_self zero_lt_one⟩
  have hp : u p = p := Subtype.ext ((hu p).symm.trans h₀)
  have hR' := zero_lt_one.trans hR
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (u.symm.continuous.continuousAt (x := p))
    R⁻¹ (inv_pos.mpr hR')
  have he : u.symm p = p := u.symm_apply_eq.mpr hp.symm
  refine ⟨max 1 δ⁻¹, fun z hz hn => ?_⟩
  rcases hn.lt_or_gt with k|k
  · rw [double, ite_eq_left k]
    exact (inside hu (mem_ball_zero_iff.mpr k)).le.trans (le_max_left _ _)
  rw [double, ite_eq_right k.not_gt, norm_turn]
  apply le_trans _ (le_max_right _ _)
  apply inv_anti₀ hδ
  by_contra! hs
  let t : ↥𝔻₀ := ⟨turn z, turn_small k⟩
  have ha : dist (u t) p < δ := by
    rw [Subtype.dist_eq, ← hu t, show p.val = 0 from rfl, dist_zero_right]
    exact hs
  have hb := hd ha
  rw [u.symm_apply_apply, he, Subtype.dist_eq, show p.val = 0 from rfl, dist_zero_right,
    show t.val = turn z from rfl, norm_turn] at hb
  exact (inv_anti₀ (zero_lt_one.trans k) hz).not_gt hb

end WP.Analysis.PlanarRegularity.Beltrami
