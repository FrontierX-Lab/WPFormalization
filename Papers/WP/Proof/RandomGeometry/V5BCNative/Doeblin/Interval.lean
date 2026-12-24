import Mathlib

/-! Ordinary interval estimates for the literal spine transition integral.
These are intermediate lemmas; they do not supply actual Bessel bounds. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.Doeblin
open Set MeasureTheory

theorem interval_length_min (L θ b : ℝ) :
    L - b - max 0 (θ - b) = min (L - θ) (L - b) := by
  rcases le_total θ b with h | h
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    ring

theorem product_div_le_min {L u v : ℝ} (hL : 0 < L)
    (hu : 0 ≤ u) (huL : u ≤ L) (hv : 0 ≤ v) (hvL : v ≤ L) :
    u * v / L ≤ min u v := by
  apply le_min
  · apply (div_le_iff₀ hL).mpr
    nlinarith
  · apply (div_le_iff₀ hL).mpr
    nlinarith

theorem transition_integral_lower (F : ℝ → ℝ) {L c θ b : ℝ}
    (hF : ContinuousOn F (Icc 0 L))
    (hlower : ∀ a ∈ Icc (0 : ℝ) L, c ≤ F a)
    (hθ : θ ∈ Ico 0 L) (hb : b ∈ Ico 0 L) :
    c * min (L - θ) (L - b) ≤
      ∫ a in Icc (max 0 (θ - b)) (L - b), F a := by
  have hlo : 0 ≤ max 0 (θ - b) := le_max_left _ _
  have hhi : L - b ≤ L := by linarith [hb.1]
  have horder : max 0 (θ - b) ≤ L - b := by
    apply max_le <;> linarith [hb.2, hθ.2]
  have hsub : Icc (max 0 (θ - b)) (L - b) ⊆ Icc (0 : ℝ) L :=
    Icc_subset_Icc hlo hhi
  have hint : IntegrableOn F (Icc (max 0 (θ - b)) (L - b)) :=
    (hF.mono hsub).integrableOn_Icc
  have hc : IntegrableOn (fun _ : ℝ => c) (Icc (max 0 (θ - b)) (L - b)) :=
    continuousOn_const.integrableOn_Icc
  calc
    _ = c * (L - b - max 0 (θ - b)) := by rw [interval_length_min]
    _ = ∫ _a in Icc (max 0 (θ - b)) (L - b), c := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr horder), smul_eq_mul]
      ring
    _ ≤ _ := setIntegral_mono_on hc hint measurableSet_Icc
      (fun a ha => hlower a (hsub ha))

end WP.V5.Brownian.Doeblin
