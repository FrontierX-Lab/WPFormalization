import Papers.WP.Proof.Spectral.Classical.UnboundedResolventReduction

/-! The real spectral gap controls the original unbounded self-adjoint
operator through its bounded inverse. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Spectral.GenericSelfAdjointGapClassical
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped ENNReal

theorem gap_coercivity :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (A : H →ₗ.[ℂ] H),
    IsSelfAdjoint A → ∀ β b : ℝ, 0 < b →
      (∀ lam ∈ realSpectrum A, b ≤ |lam-β|) →
      ∀ v : A.domain, b * ‖(v : H)‖ ≤ ‖A v - (β : ℂ) • (v : H)‖
 := by
  intro H _ _ _ _ A hA β b hb hGap v
  have hβ : IsResolventAt A (β : ℂ) := by
    by_contra hn
    have hm : β ∈ realSpectrum A := hn
    have hf := hGap β hm
    rw [sub_self,abs_zero] at hf
    exact hb.not_ge hf
  obtain ⟨R,hRight,hLeft⟩ := hβ
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have hR := bounded_real_resolvent_selfAdjoint A hFormal β R hRight
  have hZ (z : ℂ) (hz : z ∈ spectrum ℂ R) : ‖z‖ ≤ b⁻¹ := by
    by_cases h0 : z = 0
    · rw [h0,norm_zero]
      exact inv_nonneg.mpr hb.le
    have he := hR.mem_spectrum_eq_re hz
    let x := z.re
    have hz' : z = (x : ℂ) := he
    have hx : x ≠ 0 := by
      intro hx
      rw [hz',hx,Complex.ofReal_zero] at h0
      exact h0 rfl
    have hxSpec : β+x⁻¹ ∈ realSpectrum A := by
      change ¬IsResolventAt A ((β+x⁻¹ : ℝ) : ℂ)
      intro hs
      apply bounded_resolvent_inverse_notMem_spectrum A (β : ℂ) z h0 R hRight hLeft _ hz
      rw [hz',←Complex.ofReal_inv,←Complex.ofReal_add]
      exact hs
    have hDist := hGap (β+x⁻¹) hxSpec
    rw [add_sub_cancel_left,abs_inv] at hDist
    rw [hz',Complex.norm_real,Real.norm_eq_abs]
    have hp : 0 < |x| := abs_pos.mpr hx
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hp) hb).mpr hDist
  have hBound : ‖R‖ ≤ b⁻¹ := by
    have hr : (‖R‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal b⁻¹ := by
      rw [←hR.spectralRadius_eq_nnnorm,spectralRadius_eq_of_unital]
      apply iSup₂_le
      intro z hz
      have he : (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
        rw [ENNReal.ofReal,←coe_nnnorm,Real.toNNReal_coe]
      rw [he]
      exact ENNReal.ofReal_le_ofReal (hZ z hz)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
    simpa only [ENNReal.coe_toReal,coe_nnnorm,ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le)] using hh
  let y := A v-(β : ℂ) • (v : H)
  have hf : ‖(v : H)‖ ≤ b⁻¹*‖y‖ := by
    calc
      _ = ‖R y‖ := congrArg norm (hLeft v).symm
      _ ≤ _ := (R.le_opNorm y).trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
  have hMul := mul_le_mul_of_nonneg_left hf hb.le
  rw [←mul_assoc,mul_inv_cancel₀ hb.ne',one_mul] at hMul
  exact hMul

end WP.V5.Spectral.GenericSelfAdjointGapClassical
