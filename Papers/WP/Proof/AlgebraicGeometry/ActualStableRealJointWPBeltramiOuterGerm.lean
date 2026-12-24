import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiScaledGerm

/-! Two observations made outside the reflected support. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

theorem outer_germ {F : ℂ → ℂ} {ν : Coeff} {z : ℂ} (hr : 0 < r)
    (h : diskSolution F ν r) (hz : 1 + r⁻¹ < ‖z‖) :
    DifferentiableAt ℂ (residual F) z ∧ ContDiffAt ℝ 1 (residual F) z := by
  obtain ⟨_, h₀, hs, he, _, u, hu⟩ := h
  have ht : 1 < ‖z‖ := by linarith [inv_pos.mpr hr]
  have hp := zero_lt_one.trans ht
  have hn : z ≠ 0 := norm_pos_iff.mp hp
  have hm : conj z⁻¹ = turn z := by simp [turn]
  have hd : DifferentiableAt ℂ (conj ∘ F ∘ conj) z⁻¹ := by
    apply differentiableAt_conj_conj_iff.mpr
    rw [hm]
    apply he _ (mem_ball_zero_iff.mpr _)
    rw [norm_turn, inv_lt_comm₀ hp hr]
    linarith
  have hk := (hd.comp z (differentiableAt_inv hn)).inv
    (show (conj ∘ F ∘ conj) z⁻¹ ≠ 0 by
      rw [Function.comp_apply, Function.comp_apply, hm]
      exact (map_ne_zero conj).mpr (away hu h₀ ht))
  have ha : DifferentiableAt ℂ (double F) z := by
    apply hk.congr_of_eventuallyEq
    filter_upwards [double_out (H := F) ht] with w hw
    simp only [hw, Pi.inv_apply, Function.comp_apply, turn, map_inv₀]
  exact ⟨(ha.const_mul _).sub differentiableAt_id, residual_smooth hu h₀ hs z ht.ne'⟩

def anchor (r : ℝ) : ℂ := ↑(2 + r⁻¹ : ℝ)

theorem far_line {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ closedBall 0 (1 / 2)) :
    1 + r⁻¹ < ‖line (anchor r) (anchor r + 1) t + z‖ := by
  apply lt_of_lt_of_le _ (re_le_norm _)
  have hn := (abs_le.mp ((abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hz))).1
  simp only [line, add_sub_cancel_left, anchor, real_smul, mul_one, add_re, ofReal_re]
  linarith [ht.1]

theorem outer_difference (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r) :
    AnalyticAt ℝ (fun y => scale (H y) *
      (double (H y) (anchor r + 1) - double (H y) (anchor r))) x := by
  obtain ⟨hp, hq, hd⟩ := residual_family hμ h₀ hr hs h
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ
        (fun z => residual (H y) (line (anchor r) (anchor r + 1) t + z))
          (closedBall 0 (1 / 2)) := by
    filter_upwards [h] with y hy
    intro z hz
    exact ((outer_germ hr hy (far_line ht hz)).1.comp z
      (differentiableAt_id.const_add _)).differentiableWithinAt
  have h₁ := ha 0 (left_mem_Icc.mpr zero_le_one)
  have h₂ := ha 1 (right_mem_Icc.mpr zero_le_one)
  simp only [line, zero_smul, one_smul, add_zero, add_sub_cancel_left] at h₁ h₂
  have hk := difference (a := anchor r) (b := anchor r + 1) (f := residual ∘ H)
    (by norm_num : (0 : ℝ) < 1 / 2) hp hq hd
    (h.mono fun _ hy _ ht _ hz => (outer_germ hr hy (far_line ht hz)).2) h₁ h₂
  apply (hk.add (analyticAt_const (v := (1 : ℂ)))).congr
  filter_upwards with y
  simp only [Pi.add_apply, Function.comp_apply, residual]
  ring

end WP.Analysis.PlanarRegularity.Beltrami
