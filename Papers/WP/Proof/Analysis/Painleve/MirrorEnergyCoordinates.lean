import Papers.WP.Proof.Analysis.Painleve.MirrorEnergyBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section
namespace WP.Analysis.PainleveMirror

/-- Every nonzero complex value has a genuine inverse-square-root coordinate of
the prescribed norm. No slit-plane condition is placed on the value. -/
theorem exists_inverse_square_coordinate {a : ℂ} {s : ℝ}
    (hs : 0 < s) (ha : ‖a‖ = (s ^ 2)⁻¹) :
    ∃ t : ℂ, ‖t‖ = s ∧ t ^ (-2 : ℤ) = a := by
  let t : ℂ := a ^ (-(1 / 2 : ℂ))
  have he : t ^ (-2 : ℤ) = a := by
    dsimp only [t]
    rw [← Complex.cpow_mul_int]
    norm_num
  refine ⟨t, ?_, he⟩
  have hn := congrArg norm he
  rw [norm_zpow, zpow_neg, zpow_ofNat, ha, inv_inj] at hn
  nlinarith [norm_nonneg t]

/-- Actual finite PI Cauchy data satisfying the natural scaled-energy estimate
produce bounded scaled mirror Cauchy data, with their value and velocity exact. -/
theorem exists_scaled_initial_data {z a v : ℂ} {s B E : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ha : ‖a‖ = (s ^ 2)⁻¹) (hz : ‖z‖ ≤ B)
    (hE : ‖energy z a v‖ * s ^ 2 ≤ E) :
    ∃ w₀ : ℂ × ℂ, ‖w₀.1‖ = 1 ∧ ‖w₀.2‖ ≤ 9 * B + E / 2 + 3 ∧
      ((s : ℂ) * w₀.1) ^ (-2 : ℤ) = a ∧
      velocity z ((s : ℂ) * w₀.1) ((s : ℂ) ^ (-2 : ℤ) * w₀.2) = v := by
  obtain ⟨t₀, ht₀, he⟩ := exists_inverse_square_coordinate hs ha
  obtain ⟨t, _hsign, ht, hte, hbound⟩ :=
    exists_sign_with_scaled_bound hs hs₁ ht₀ hz (by simpa only [he] using hE)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht' : t ≠ 0 := by intro h; simp [h] at ht; linarith
  let q := recoverXi z t v
  refine ⟨(t / (s : ℂ), (s : ℂ) ^ 2 * q), ?_, ?_, ?_, ?_⟩
  · simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, ht]
    exact div_self hs.ne'
  · simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      mul_comm (s ^ 2)] using hbound
  · have hst : (s : ℂ) * (t / (s : ℂ)) = t := by field_simp
    simpa only [hst] using hte.trans he
  · have hst : (s : ℂ) * (t / (s : ℂ)) = t := by field_simp
    have hsq : (s : ℂ) ^ (-2 : ℤ) * ((s : ℂ) ^ 2 * q) = q := by
      simp only [zpow_neg, zpow_ofNat]
      field_simp
    simpa only [hst, hsq] using velocity_recoverXi z t v ht'

end WP.Analysis.PainleveMirror
