import Papers.WP.Proof.Analysis.ComplexCharacteristic
/-! The actual branch is regular along the entire real deformation segment
for exactly the printed off-segment t-domain, including small nonreal t. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsCharacteristicProof
open Set WP.Analysis

lemma characteristic_t_ne_zero (Y : ℝ) (_hY : 0 ≤ Y) (t : ℂ)
    (ht : ¬(t.im=0 ∧ t.re ∈ Icc (-2*Real.sqrt Y) (2*Real.sqrt Y))) : t ≠ 0 := by
  intro he
  subst t
  apply ht
  simp only [Complex.zero_im,Complex.zero_re,true_and,mem_Icc]
  constructor <;> nlinarith [Real.sqrt_nonneg Y]

lemma off_segment_real_exterior (Y : ℝ) (hY : 0 ≤ Y) (t : ℂ)
    (ht : ¬(t.im=0 ∧ t.re ∈ Icc (-2*Real.sqrt Y) (2*Real.sqrt Y)))
    (hi : t.im=0) : 4*Y < ‖t‖^2 := by
  have hnot : ¬t.re ∈ Icc (-2*Real.sqrt Y) (2*Real.sqrt Y) := fun h => ht ⟨hi,h⟩
  rw [Complex.sq_norm,Complex.normSq_apply,hi]
  have hsq := Real.sq_sqrt hY
  have hsq0 := Real.sqrt_nonneg Y
  by_cases hl : -2*Real.sqrt Y ≤ t.re
  · have hr : 2*Real.sqrt Y < t.re := lt_of_not_ge (fun hh => hnot ⟨hl,hh⟩)
    nlinarith [sq_nonneg (t.re-2*Real.sqrt Y)]
  · have hr : t.re < -2*Real.sqrt Y := lt_of_not_ge hl
    nlinarith [sq_nonneg (t.re+2*Real.sqrt Y)]

lemma characteristic_slit_off_segment (Y : ℝ) (hY : 0 ≤ Y) (t : ℂ)
    (ht : ¬(t.im=0 ∧ t.re ∈ Icc (-2*Real.sqrt Y) (2*Real.sqrt Y)))
    (u : ℝ) (hu : u ∈ Icc 0 Y) : 1-4*(u:ℂ)/t^2 ∈ Complex.slitPlane := by
  by_cases hi : t.im=0
  · exact characteristic_slit_of_norm Y hY t (off_segment_real_exterior Y hY t ht hi) u hu
  by_cases hu0 : u=0
  · subst u
    simpa only [Complex.ofReal_zero,mul_zero,zero_div,sub_zero] using Complex.one_mem_slitPlane
  by_cases hr : t.re=0
  · apply Or.inl
    have hnum : (4*(u:ℂ)).re*(t^2).re+(4*(u:ℂ)).im*(t^2).im ≤ 0 := by
      norm_num [pow_two,Complex.mul_re,Complex.mul_im,hr]
      nlinarith [mul_nonneg hu.1 (sq_nonneg t.im)]
    have hq : (4*(u:ℂ)/t^2).re ≤ 0 := by
      rw [Complex.div_re,←add_div]
      exact div_nonpos_of_nonpos_of_nonneg hnum (Complex.normSq_nonneg _)
    simp only [Complex.sub_re,Complex.one_re]
    linarith
  · apply Or.inr
    have ht0 := characteristic_t_ne_zero Y hY t ht
    have hn : Complex.normSq (t^2) ≠ 0 := by simpa only [ne_eq,Complex.normSq_eq_zero] using (pow_ne_zero 2 ht0)
    have hnum : (4*(u:ℂ)).im*(t^2).re-(4*(u:ℂ)).re*(t^2).im ≠ 0 := by
      have he : (4*(u:ℂ)).im*(t^2).re-(4*(u:ℂ)).re*(t^2).im = -(4*u*(2*t.re*t.im)) := by
        norm_num [pow_two,Complex.mul_re,Complex.mul_im]
        ring_nf
        simp
      rw [he]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hu0)
        (mul_ne_zero (mul_ne_zero (by norm_num) hr) hi))
    have hq : (4*(u:ℂ)/t^2).im ≠ 0 := by
      rw [Complex.div_im,←sub_div]
      exact div_ne_zero hnum hn
    simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero] using hq

end WP.V5.FoundationsCharacteristicProof
