import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevStraightAiryLocal
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryRayAlignment
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryExteriorStokes

/-! Comparing the straight physical Airy sectors with the analytic pullback sectors. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix ActualAiry PainleveKapaevActual

private theorem kapaevAiryCoordinate_sector_pairs {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ ≤ a) (j k : Fin 4)
    (hj : u ∈ airyCone j) (hk : kapaevAiryCoordinate a u ∈ airyCone k) :
    j = k ∨ (j = 0 ∧ k = 1) ∨ (j = 3 ∧ k = 2) := by
  obtain ⟨hPos, hNeg⟩ := kapaevAiryCoordinate_arg_same_half ha hu hNorm
  fin_cases j
  · change u.im < 0 ∧ _ at hj
    have h := (hNeg hj.1).2
    fin_cases k
    · decide
    · decide
    · exact ((normalizedAiry_cone2_arg hk).1.not_gt h).elim
    · have h' := (normalizedAiry_cone3_arg hk).1
      exfalso
      linarith only [h, h', Real.pi_pos]
  · have hU := (normalizedAiry_cone1_arg hj).1
    change u.im < 0 ∧ _ at hj
    obtain ⟨hL, hH⟩ := hNeg hj.1
    fin_cases k
    · have h' := (normalizedAiry_cone0_arg hk).2
      exfalso
      linarith only [hL, hU, h']
    · decide
    · exact ((normalizedAiry_cone2_arg hk).1.not_gt hH).elim
    · have h' := (normalizedAiry_cone3_arg hk).1
      exfalso
      linarith only [hH, h', Real.pi_pos]
  · have hU := (normalizedAiry_cone2_arg hj).2
    change 0 < u.im ∧ _ at hj
    obtain ⟨hL, hH⟩ := hPos hj.1
    fin_cases k
    · have h' := (normalizedAiry_cone0_arg hk).2
      exfalso
      linarith only [hL, h', Real.pi_pos]
    · exact ((normalizedAiry_cone1_arg hk).2.not_gt hL).elim
    · decide
    · have h' := (normalizedAiry_cone3_arg hk).1
      exfalso
      linarith only [hH, hU, h']
  · change 0 < u.im ∧ _ at hj
    have h := (hPos hj.1).1
    fin_cases k
    · have h' := (normalizedAiry_cone0_arg hk).2
      exfalso
      linarith only [h, h', Real.pi_pos]
    · exact ((normalizedAiry_cone1_arg hk).2.not_gt h).elim
    · decide
    · decide

private theorem lowerStokes_mul_inverse_I : lowerStokes I * lowerStokes (-I) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes, Matrix.mul_apply, Fin.sum_univ_two]

/-- Moving the left jumps to straight rays changes the local frame by a lower Stokes factor. -/
theorem kapaevStraightAiryLocalR_eq_adjusted {a : ℝ} (ha : 0 < a) {u : ℂ}
    (hu : u ∈ slitPlane) (hNorm : ‖u‖ ≤ a)
    (hU : u ∈ normalizedAiryDomain) (hZ : kapaevAiryCoordinate a u ∈ normalizedAiryDomain) :
    ∃ s : ℂ, (s = 0 ∨ s = I ∨ s = -I) ∧
      kapaevStraightAiryLocalR a u = kapaevAiryLocalR a u * lowerStokes s ∧
      (s ≠ 0 → 2 * Real.pi / 3 ≤ |arg u| ∧
        |arg (kapaevAiryCoordinate a u)| ≤ 2 * Real.pi / 3) := by
  rw [normalizedAiryDomain_eq, Set.mem_iUnion] at hU hZ
  obtain ⟨j, hj⟩ := hU
  obtain ⟨k, hk⟩ := hZ
  have hOriginal : kapaevAiryLocalR a u = kapaevStraightAiryExtension a k u := by
    rw [kapaevAiryLocalR, normalizedAiryR_on_cone k hk, kapaevStraightAiryExtension]
  rw [hOriginal, kapaevStraightAiryLocalR_on_cone a j hj]
  rcases kapaevAiryCoordinate_sector_pairs ha hu hNorm j k hj hk with he | hLower | hUpper
  · subst k
    refine ⟨0, Or.inl rfl, ?_, fun h => (h rfl).elim⟩
    have hZero : lowerStokes 0 = 1 := by
      ext i l
      fin_cases i <;> fin_cases l <;> simp [lowerStokes]
    rw [hZero, mul_one]
  · obtain ⟨rfl, rfl⟩ := hLower
    refine ⟨-I, Or.inr (Or.inr rfl), ?_, fun _ => ?_⟩
    · have h := kapaevStraightAiryExtension_jump a 0 u
      change kapaevStraightAiryExtension a 1 u =
        kapaevStraightAiryExtension a 0 u * lowerStokes I at h
      rw [h, mul_assoc, lowerStokes_mul_inverse_I, mul_one]
    · have h₀ := (normalizedAiry_cone0_arg hj).2
      obtain ⟨h₁, h₂⟩ := normalizedAiry_cone1_arg hk
      rw [abs_of_neg (by linarith only [h₀, Real.pi_pos]), abs_of_nonpos h₂]
      constructor <;> linarith only [h₀, h₁]
  · obtain ⟨rfl, rfl⟩ := hUpper
    refine ⟨I, Or.inr (Or.inl rfl), ?_, fun _ => ?_⟩
    · exact kapaevStraightAiryExtension_jump a 2 u
    · have h₀ := (normalizedAiry_cone3_arg hj).1
      obtain ⟨h₁, h₂⟩ := normalizedAiry_cone2_arg hk
      rw [abs_of_pos (by linarith only [h₀, Real.pi_pos]), abs_of_nonneg h₁]
      exact ⟨h₀.le, h₂⟩

end WP.Analysis.PainleveKapaevSaddleActual
