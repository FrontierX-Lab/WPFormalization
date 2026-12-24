import Papers.WP.Proof.Analysis.Painleve.MirrorEnergyAlgebra

noncomputable section
namespace WP.Analysis.PainleveMirror

/-- The natural energy scale controls the squared first mirror velocity with
four powers of the small inverse-square-root scale. -/
theorem thetaVelocity_square_bound {z t v : ℂ} {s B E : ℝ}
    (hs : 0 < s) (ht : ‖t‖ = s) (hz : ‖z‖ ≤ B)
    (hE : ‖energy z (t ^ (-2 : ℤ)) v‖ * s ^ 2 ≤ E) :
    ‖thetaVelocity t v ^ 2 - 1‖ ≤ (3 * B + E / 4) * s ^ 4 := by
  have ht₀ : t ≠ 0 := by intro h; simp [h] at ht; linarith
  rw [thetaVelocity_energy z t v ht₀]
  calc
    _ ≤ ‖-3 * z * t ^ 4‖ + ‖(1 / 4 : ℂ) * energy z (t ^ (-2 : ℤ)) v * t ^ 6‖ := norm_add_le _ _
    _ = 3 * ‖z‖ * s ^ 4 + (‖energy z (t ^ (-2 : ℤ)) v‖ * s ^ 2) * s ^ 4 / 4 := by
      simp only [norm_mul, norm_pow, ht, norm_div, norm_one, norm_neg]
      norm_num
      ring
    _ ≤ 3 * B * s ^ 4 + E * s ^ 4 / 4 := by gcongr
    _ = _ := by ring

/-- A theta sign near the positive first mirror velocity gives a bounded scaled
second coordinate. No asymptotic expansion is used. -/
theorem recoverXi_scaled_bound {z t v : ℂ} {s B E : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ht : ‖t‖ = s) (hz : ‖z‖ ≤ B)
    (hE : ‖energy z (t ^ (-2 : ℤ)) v‖ * s ^ 2 ≤ E)
    (hnear : ‖thetaVelocity t v - 1‖ ≤ ‖thetaVelocity t v ^ 2 - 1‖) :
    ‖recoverXi z t v‖ * s ^ 2 ≤ 9 * B + E / 2 + 3 := by
  have ht₀ : t ≠ 0 := by intro h; simp [h] at ht; linarith
  have hsmall := hnear.trans (thetaVelocity_square_bound hs ht hz hE)
  have hn : ‖recoverXi z t v‖ * s ^ 6 ≤
      2 * ((3 * B + E / 4) * s ^ 4) + 3 * B * s ^ 4 + 3 * s ^ 5 := by
    calc
      _ = ‖recoverXi z t v * t ^ 6‖ := by rw [norm_mul, norm_pow, ht]
      _ = ‖2 * (1 - thetaVelocity t v) - 3 * z * t ^ 4 - 3 * t ^ 5‖ := by rw [recoverXi_scaled_identity z t v ht₀]
      _ ≤ ‖2 * (1 - thetaVelocity t v)‖ + ‖3 * z * t ^ 4‖ + ‖3 * t ^ 5‖ := by
        have h₁ := norm_sub_le (2 * (1 - thetaVelocity t v)) (3 * z * t ^ 4)
        have h₂ := norm_sub_le (2 * (1 - thetaVelocity t v) - 3 * z * t ^ 4) (3 * t ^ 5)
        linarith
      _ = 2 * ‖thetaVelocity t v - 1‖ + 3 * ‖z‖ * s ^ 4 + 3 * s ^ 5 := by
        simp only [norm_mul, norm_pow, ht, norm_sub_rev (1 : ℂ)]
        norm_num
      _ ≤ _ := by gcongr
  have hsn : 0 < s ^ 4 := by positivity
  apply le_of_mul_le_mul_right (a := s ^ 4) _ hsn
  calc
    ‖recoverXi z t v‖ * s ^ 2 * s ^ 4 = ‖recoverXi z t v‖ * s ^ 6 := by ring
    _ ≤ 2 * ((3 * B + E / 4) * s ^ 4) + 3 * B * s ^ 4 + 3 * s ^ 5 := hn
    _ = (9 * B + E / 2 + 3 * s) * s ^ 4 := by ring
    _ ≤ (9 * B + E / 2 + 3) * s ^ 4 := by gcongr; linarith

/-- Choosing one of the two genuine inverse-square-root signs controls the
scaled second mirror coordinate uniformly from the actual energy. -/
theorem exists_sign_with_scaled_bound {z t₀ v : ℂ} {s B E : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (ht₀ : ‖t₀‖ = s) (hz : ‖z‖ ≤ B)
    (hE : ‖energy z (t₀ ^ (-2 : ℤ)) v‖ * s ^ 2 ≤ E) :
    ∃ t : ℂ, (t = t₀ ∨ t = -t₀) ∧ ‖t‖ = s ∧
      t ^ (-2 : ℤ) = t₀ ^ (-2 : ℤ) ∧
      ‖recoverXi z t v‖ * s ^ 2 ≤ 9 * B + E / 2 + 3 := by
  rcases min_distance_to_sign_le_square_error (thetaVelocity t₀ v) with h | h
  · exact ⟨t₀, Or.inl rfl, ht₀, rfl, recoverXi_scaled_bound hs hs₁ ht₀ hz hE h⟩
  · refine ⟨-t₀, Or.inr rfl, by simpa using ht₀, invSquare_neg t₀, ?_⟩
    apply recoverXi_scaled_bound hs hs₁ (by simpa using ht₀) hz
      (by simpa only [invSquare_neg] using hE)
    simpa only [thetaVelocity_neg, neg_sq] using h

end WP.Analysis.PainleveMirror
