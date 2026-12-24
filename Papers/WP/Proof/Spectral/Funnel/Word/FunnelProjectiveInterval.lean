import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelWordProof
open Set Real

def projectiveStep (κ a r : ℝ) : ℝ := ((κ+κ⁻¹)*a-r)⁻¹

lemma projective_denominator_bound (κ a r : ℝ) (hκ : 1<κ)
    (ha : 1≤|a|) (hr : r∈Icc (-κ⁻¹) κ⁻¹) :
    κ*|a|≤|(κ+κ⁻¹)*a-r| := by
  have hp : 0<κ := by linarith
  have hi : 0<κ⁻¹ := inv_pos.mpr hp
  have har : |r|≤κ⁻¹ := abs_le.mpr hr
  have ht := abs_sub_abs_le_abs_sub ((κ+κ⁻¹)*a) r
  rw [abs_mul,abs_of_pos (add_pos hp hi)] at ht
  nlinarith [mul_nonneg (le_of_lt hi) (sub_nonneg.mpr ha)]

lemma projective_denominator_ne_zero (κ a r : ℝ) (hκ : 1<κ)
    (ha : 1≤|a|) (hr : r∈Icc (-κ⁻¹) κ⁻¹) :
    (κ+κ⁻¹)*a-r≠0 := by
  have h:=projective_denominator_bound κ a r hκ ha hr
  have hp : 0<κ*|a| := mul_pos (by linarith) (by linarith)
  exact abs_pos.mp (lt_of_lt_of_le hp h)

lemma projectiveStep_mem (κ a r : ℝ) (hκ : 1<κ)
    (ha : 1≤|a|) (hr : r∈Icc (-κ⁻¹) κ⁻¹) :
    projectiveStep κ a r∈Icc (-κ⁻¹) κ⁻¹ := by
  apply abs_le.mp
  unfold projectiveStep
  rw [abs_inv]
  apply inv_anti₀ (by linarith : 0<κ)
  have h:=projective_denominator_bound κ a r hκ ha hr
  nlinarith [mul_nonneg (show 0≤κ by linarith) (sub_nonneg.mpr ha)]

lemma projectiveStep_continuousOn (κ a : ℝ) (hκ : 1<κ) (ha : 1≤|a|) :
    ContinuousOn (projectiveStep κ a) (Icc (-κ⁻¹) κ⁻¹) := by
  apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
  intro r hr
  exact projective_denominator_ne_zero κ a r hκ ha hr

end WP.V5.Spectral.FunnelWordProof
