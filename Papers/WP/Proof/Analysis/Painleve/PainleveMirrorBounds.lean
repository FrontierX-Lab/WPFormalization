import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorScaled
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
open Set Metric
open scoped Topology NNReal
namespace WP.Analysis.PainleveMirror

/-- Bounds are obtained from the actual polynomial and its complex derivative on an actual
compact ball. No estimate or solution is supplied as an interface field or hypothesis. -/
theorem exists_residual_bounds (D : ℝ) : ∃ H : ℝ, 1 ≤ H ∧
    (∀ p ∈ closedBall (0 : MirrorInput) D, ‖scaledResidual p‖ ≤ H) ∧
    (∀ p ∈ closedBall (0 : MirrorInput) D, ‖fderiv ℂ scaledResidual p‖ ≤ H) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : MirrorInput) D).exists_bound_of_continuousOn
    scaledResidual_contDiff.continuous.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : MirrorInput) D).exists_bound_of_continuousOn
    (scaledResidual_contDiff.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 (max M K), le_max_left _ _, ?_, ?_⟩
  · exact fun p hp => (hM p hp).trans ((le_max_left M K).trans (le_max_right _ _))
  · exact fun p hp => (hK p hp).trans ((le_max_right M K).trans (le_max_right _ _))

private theorem input_in_ball {B C s : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {z₀ Z : ℂ} (hz₀ : ‖z₀‖ ≤ B)
    (hZ : Z ∈ closedBall 0 4) {w₀ w : MirrorState}
    (hT : ‖w₀.1‖ ≤ 1) (hQ : ‖w₀.2‖ ≤ C) (hw : w ∈ closedBall w₀ 9) :
    ((s : ℂ),z₀,Z,w) ∈ closedBall (0 : MirrorInput) (B + C + 20) := by
  have hZ' : ‖Z‖ ≤ 4 := by simpa using hZ
  have hw₀ : ‖w₀‖ ≤ C + 1 := by
    rw [Prod.norm_def, max_le_iff]
    constructor <;> linarith
  have hd : ‖w - w₀‖ ≤ 9 := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hw' : ‖w‖ ≤ C + 10 := by
    calc
      ‖w‖ = ‖(w - w₀) + w₀‖ := by congr 1; abel
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ C + 10 := by linarith
  simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  exact ⟨by linarith, by linarith, by linarith,
    by linarith [norm_fst_le w], by linarith [norm_snd_le w]⟩

private theorem small_fourth_power {H s : ℝ} (hH : 1 ≤ H)
    (hs : 0 ≤ s) (hsmall : s ≤ (16 * H)⁻¹) : s ≤ 1 ∧ s ^ 4 * H ≤ 1 / 16 := by
  have hHp : 0 < H := by linarith
  have hs1 : s ≤ 1 := hsmall.trans (inv_le_one_of_one_le₀ (by nlinarith))
  have h3 : s ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hs hs1 3
  have hs4 : s ^ 4 ≤ s := by
    calc
      s ^ 4 = s * s ^ 3 := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left h3 hs
      _ = s := mul_one s
  refine ⟨hs1, (mul_le_mul_of_nonneg_right hs4 hHp.le).trans ?_⟩
  calc
    s * H ≤ (16 * H)⁻¹ * H := mul_le_mul_of_nonneg_right hsmall hHp.le
    _ = 1 / 16 := by field_simp

/-- Uniform quantitative bounds for the actual rescaled mirror system. The positive threshold
is derived from the fixed compact parameter box and depends only on `B,C`, not on the center,
initial state or scaling parameter. Picard constants are exactly `M=2`, `K=1/8`, `R=9`, `r=4`. -/
theorem exists_uniform_scaledField_bounds (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z₀ : ℂ, ‖z₀‖ ≤ B →
      ∀ Z ∈ closedBall (0 : ℂ) 4, ∀ w₀ : MirrorState,
        ‖w₀.1‖ ≤ 1 → ‖w₀.2‖ ≤ C →
        (∀ w ∈ closedBall w₀ 9, ‖scaledField s z₀ (Z,w)‖ ≤ 2) ∧
        LipschitzOnWith (1 / 8 : ℝ≥0) (fun w => scaledField s z₀ (Z,w)) (closedBall w₀ 9) ∧
        (∀ w ∈ closedBall w₀ 9, ‖(scaledField s z₀ (Z,w)).1 - 1‖ ≤ 1 / 6) := by
  obtain ⟨H,hH,hM,hK⟩ := exists_residual_bounds (B + C + 20)
  refine ⟨(16 * H)⁻¹, by positivity, ?_⟩
  intro s hs hsmall z₀ hz₀ Z hZ w₀ hT hQ
  have hH0 : 0 ≤ H := by linarith
  obtain ⟨hs1,hbound⟩ := small_fourth_power hH hs.le hsmall
  have hin (w : MirrorState) (hw : w ∈ closedBall w₀ 9) :
      ((s : ℂ),z₀,Z,w) ∈ closedBall (0 : MirrorInput) (B + C + 20) :=
    input_in_ball hB hC hs.le hs1 hz₀ hZ hT hQ hw
  have hres (w : MirrorState) (hw : w ∈ closedBall w₀ 9) :
      ‖(s : ℂ) ^ 4 • scaledResidual ((s : ℂ),z₀,Z,w)‖ ≤ (1 / 16 : ℝ) := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hM _ (hin w hw)) (by positivity)).trans hbound
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [scaledField_eq_residual]
    calc
      _ ≤ ‖((1,0) : MirrorState)‖ + ‖(s : ℂ) ^ 4 • scaledResidual ((s : ℂ),z₀,Z,w)‖ := norm_add_le _ _
      _ ≤ 2 := by simpa using (show (1 : ℝ) + ‖(s : ℂ) ^ 4 • scaledResidual ((s : ℂ),z₀,Z,w)‖ ≤ 2 by linarith [hres w hw])
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro v hv w hw
    have hd := (convex_closedBall (0 : MirrorInput) (B + C + 20)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (fun p _ => scaledResidual_contDiff.differentiable (by simp) p)
      hK (hin w hw) (hin v hv)
    have hd' : ‖scaledResidual ((s : ℂ),z₀,Z,v) - scaledResidual ((s : ℂ),z₀,Z,w)‖ ≤
        H * ‖v - w‖ := by simpa using hd
    rw [scaledField_eq_residual, scaledField_eq_residual, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    calc
      _ ≤ s ^ 4 * (H * ‖v - w‖) := mul_le_mul_of_nonneg_left hd' (by positivity)
      _ ≤ (1 / 8 : ℝ≥0) * ‖v - w‖ := by
        norm_num
        nlinarith [norm_nonneg (v - w), mul_le_mul_of_nonneg_right hbound (norm_nonneg (v-w))]
  · intro w hw
    have h := (norm_fst_le ((s : ℂ) ^ 4 • scaledResidual ((s : ℂ),z₀,Z,w))).trans (hres w hw)
    rw [scaledField_eq_residual]
    change ‖1 + ((s : ℂ) ^ 4 • scaledResidual ((s : ℂ),z₀,Z,w)).1 - 1‖ ≤ 1 / 6
    rw [add_sub_cancel_left]
    linarith

theorem picard_numerical_constraints : (4 : ℝ) * 2 ≤ 9 ∧ (4 : ℝ) * (1 / 8) < 1 := by
  norm_num

end WP.Analysis.PainleveMirror
