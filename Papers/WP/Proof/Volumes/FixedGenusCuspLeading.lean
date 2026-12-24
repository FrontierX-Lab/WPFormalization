import Papers.WP.Proof.Volumes.FixedGenusBoundaryCoefficients
import Papers.WP.Proof.Volumes.FixedGenusCriticalGamma
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.Normalization

/-! Positive leading cusp asymptotics from the literal critical coefficients. -/

noncomputable section
open Filter Set
open scoped Topology
universe u v
namespace WP.FixedGenus
open WP.Analysis WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.FixedGenusMarked WP.V5.Stage1.FixedGenusTails

private lemma principalPole_normalized_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (realCoeff (principalPole k) n * xCritical ^ n) /
      ((n : ℝ) + 2) ^ ((k : ℝ) / 2 - 1)) atTop (𝓝 ((Real.Gamma ((k : ℝ) / 2))⁻¹)) := by
  let a := (k : ℝ) / 2 - 2
  let J := Real.Gamma ((k : ℝ) / 2)
  let w : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hJ : 0 < J := Real.Gamma_pos_of_pos (by positivity)
  obtain ⟨C, x₀, hC, _, hbound⟩ := gamma_ratio_relative_error a (-1)
  have hw : Tendsto w atTop atTop := by
    simpa only [w, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hlim : Tendsto (fun n => C / w n) atTop (𝓝 0) := hw.const_div_atTop _
  have hnorm : Tendsto (fun n => Real.Gamma (w n + a) /
      (Real.Gamma (w n + (-1)) * Real.rpow (w n) (a - (-1))) - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hw.eventually_ge_atTop x₀] with n hn
    simpa only [Real.norm_eq_abs] using hbound (w n) hn
  have hcorr := (hnorm.add_const 1).div_const J
  simp only [zero_add, one_div, sub_add_cancel] at hcorr
  apply hcorr.congr
  intro n
  have hx : 0 < w n := by dsimp [w]; positivity
  have hg : Real.Gamma (w n + (-1)) ≠ 0 := (Real.Gamma_pos_of_pos (by dsimp [w]; linarith)).ne'
  have hx0 : (w n) ^ (a - (-1)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have he₁ : w n + a = (n : ℝ) + (k : ℝ) / 2 := by dsimp [w, a]; ring
  have he₂ : w n + (-1) = (n : ℝ) + 1 := by dsimp [w]; ring
  have he₃ : a - (-1) = (k : ℝ) / 2 - 1 := by dsimp [a]; ring
  rw [principalPole_coeff_gamma k hk, ← he₁, ← he₂, ← he₃]
  change Real.Gamma (w n + a) /
    (Real.Gamma (w n + (-1)) * w n ^ (a - (-1))) / J =
      Real.Gamma (w n + a) / (J * Real.Gamma (w n + (-1))) / w n ^ (a - (-1))
  ring

private lemma marked_four_numeric_leading (P : PsiTheory) (g : ℕ) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => realCoeff (iteratedDeriv 4 (Phi P g)) n *
      xCritical ^ n / ((n : ℝ) + 1) ^ ((5 * (g : ℝ) - 5) / 2 + 4 - 1))
        atTop (𝓝 L) := by
  obtain ⟨d⟩ := exists_criticalFoldData
  let k := complexity g 4 + dimension g 4
  let β := (k : ℝ) / 2 - 1
  let c := criticalCoefficient P g 4 / d.c ^ k
  have hk : 3 ≤ k := by dsimp [k, complexity, dimension]; omega
  have hs : Stable g 4 := by unfold Stable; omega
  have hc : 0 < c := div_pos (criticalCoefficient_pos P g 4 hs) (pow_pos d.c_pos _)
  have hG : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by
    have h : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity)
  refine ⟨c / Real.Gamma ((k : ℝ) / 2), div_pos hc hG, ?_⟩
  have h₀ := cusp_marked_principal_normalized_limit d P g 4 hs hk
  have h₁ := (principalPole_normalized_limit k (by omega)).const_mul c
  have h₂ := h₀.add h₁
  simp only [zero_add, ← div_eq_mul_inv] at h₂
  have hmarked : Tendsto (fun n : ℕ => realCoeff (iteratedDeriv 4 (Phi P g)) n *
      xCritical ^ n / ((n : ℝ) + 2) ^ β) atTop (𝓝 (c / Real.Gamma ((k : ℝ) / 2))) := by
    apply h₂.congr
    intro n
    let W := ((n : ℝ) + 2) ^ β
    have hW : W ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    change ((_ - c * _) * xCritical ^ n) / W + c * (_ * xCritical ^ n / W) = _ * xCritical ^ n / W
    ring
  have hratio : Tendsto (fun n : ℕ => (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ β) atTop (𝓝 1) := by
    have h := shifted_power_ratio_tendsto 1 β
    apply h.congr
    intro n
    congr 1
    push_cast
    congr 1
    ring
  have h := hmarked.mul hratio
  simp only [mul_one] at h
  apply h.congr
  intro n
  have hw : 0 < (n : ℝ) + 2 := by positivity
  have hw₁ : 0 < (n : ℝ) + 1 := by positivity
  have he : β = (5 * (g : ℝ) - 5) / 2 + 4 - 1 := by
    dsimp [β, k, complexity, dimension]
    rw [show 2 * g + 4 - 2 = 2 * g + 2 by omega, show 3 * g + 4 - 3 = 3 * g + 1 by omega]
    push_cast
    ring
  rw [← he, Real.div_rpow hw.le hw₁.le]
  field_simp [(Real.rpow_pos_of_pos hw β).ne', (Real.rpow_pos_of_pos hw₁ β).ne']

/-- Positive fixed-genus cusp leading constant for the actual WP volume.
The coefficient comparison uses the fourth marked derivative only. -/
theorem fixed_genus_cusp_positive_leading (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (g : ℕ) : ∃ B : ℝ, 0 < B ∧
      Tendsto (fun n : ℕ => cuspVolume G g n / fixedGenusCuspScale g n) atTop (𝓝 B) := by
  obtain ⟨L, hL, h⟩ := marked_four_numeric_leading P g
  let B := L * xCritical ^ 4
  refine ⟨B, mul_pos hL (pow_pos critical_x_pos _), ?_⟩
  have hm : Tendsto (fun n : ℕ => fixedGenusMarkedCoefficient P G g 4 n *
      xCritical ^ n / Real.rpow ((n : ℝ) + 1) ((5 * (g : ℝ) - 5) / 2 + 4 - 1)) atTop (𝓝 L) := by
    apply h.congr
    intro n
    have hs : Stable g (n + 4) := by unfold Stable; omega
    rw [derivative_coefficient_volume, fixedGenusMarkedCoefficient, ite_eq_left hs,
      Geometry.cuspVolume_eq_volumeModel P G g _ hs]
    rfl
  let Q : ℕ → ℝ := fun n =>
    (((n + 4).factorial : ℝ) / ((n.factorial : ℝ) * ((n : ℝ) + 1)^4)) *
      Real.rpow (((n : ℝ) + 1 + 4) / ((n : ℝ) + 1)) ((5 * (g : ℝ) - 7) / 2)
  have hQ : Tendsto Q atTop (𝓝 1) := by
    simpa only [Q, Nat.cast_ofNat, one_mul] using
      (factorial_ratio_tendsto 4).mul (shifted_power_ratio_tendsto 4 ((5 * (g : ℝ) - 7) / 2))
  have htail := (hm.mul_const (xCritical ^ 4)).div hQ one_ne_zero
  simp only [div_one] at htail
  apply (tendsto_add_atTop_iff_nat 4).mp
  apply htail.congr'
  have hnon : ∀ᶠ n in atTop, Q n ≠ 0 :=
    hQ.eventually (isOpen_compl_singleton.mem_nhds (show (1 : ℝ) ≠ 0 by norm_num))
  filter_upwards [hnon] with n hn
  have hs : Stable g (n + 4) := by unfold Stable; omega
  have he := eventual_stable_normalization P G g 4 n hs
  norm_num only [Nat.cast_ofNat] at he
  change (fixedGenusMarkedCoefficient P G g 4 n * xCritical ^ n /
    Real.rpow ((n : ℝ) + 1) ((5 * (g : ℝ) - 5) / 2 + 4 - 1)) * xCritical ^ 4 / Q n = _
  rw [he]
  change ((cuspVolume G g (n + 4) / fixedGenusCuspScale g (n + 4)) *
    _ * _ / xCritical ^ 4) * xCritical ^ 4 / Q n = _
  rw [div_mul_cancel₀ _ (pow_ne_zero _ critical_x_pos.ne'), mul_assoc]
  change (_ * Q n) / Q n = _
  exact mul_div_cancel_right₀ _ hn

end WP.FixedGenus
