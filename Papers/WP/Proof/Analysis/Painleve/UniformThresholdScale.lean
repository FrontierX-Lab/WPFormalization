import Papers.WP.Proof.Analysis.Painleve.ThresholdCenters

noncomputable section
namespace WP.Analysis.PainleveLineContinuation

/-- A single positive scale meets the actual local-disk threshold, the initial
line margin, and the initial value bound simultaneously. -/
theorem exists_uniform_threshold_scale {s₀ ρ M : ℝ} (hs₀ : 0<s₀) (hρ : 0<ρ) (hM : 0≤M) :
    ∃ s>0, s≤s₀ ∧ 3*s≤ρ ∧ M+1≤(s^2)⁻¹ := by
  let s := min s₀ (min 1 (min (ρ/3) (M+2)⁻¹))
  have hs : 0<s := by dsimp [s]; positivity
  have hs₀' : s≤s₀ := min_le_left _ _
  have hs1 : s≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsρ : s≤ρ/3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsM : s≤(M+2)⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMpos : 0<M+2 := by linarith
  have hprod : s^2*(M+2)≤1 := calc
    s^2*(M+2)≤s*(M+2) := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]) hMpos.le
    _ ≤ (M+2)⁻¹*(M+2) := mul_le_mul_of_nonneg_right hsM hMpos.le
    _ = 1 := inv_mul_cancel₀ hMpos.ne'
  have hs2 : 0<s^2 := sq_pos_of_pos hs
  have hA : M+2≤(s^2)⁻¹ := by
    apply (mul_le_mul_iff_right₀ hs2).mp
    calc
      s^2*(M+2) ≤ 1 := hprod
      _ = s^2*(s^2)⁻¹ := (mul_inv_cancel₀ hs2.ne').symm
  exact ⟨s,hs,hs₀',by linarith,by linarith⟩

end WP.Analysis.PainleveLineContinuation
