import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureLinearBound
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace

/-! The original leading orbital remainder bound in the real quotient norm. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory ContinuousLinearMap DetectorProof
open scoped ENNReal

set_option maxHeartbeats 1000000 in
-- The remainder bound compares the polynomial integral with the signed variation norm.
/-- The full signed remainder is controlled by the printed real-axis quotient norm. -/
theorem original_leading_polynomial_remainder_bound (b : HuangBump) (q : Polynomial ℝ) :
    |huangLeadingOrbital (huangPolynomialTest b (Polynomial.X*q)) -
      (Polynomial.X*q).eval (huangMultiplierA b)| ≤ 5 * realPolynomialNorm q := by
  let m := originalLeadingMu₀ b
  let I := Icc (0:ℝ) 1
  let p := Polynomial.X*q
  let f (s : I) := p.eval (s:ℝ)
  let N := realPolynomialNorm q
  let P := (lsmul ℝ ℝ (E := ℝ)).flip
  have hTV : m.variation univ < 5 := original_leading_mu₀_variation_lt_five b
  have hFin : m.variation univ < ⊤ := hTV.trans_le le_top
  let : IsFiniteMeasure m.variation := ⟨hFin⟩
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound₂ zero_le_one
    intro x y
    change ‖y*x‖ ≤ 1 * ‖x‖ * ‖y‖
    rw [norm_mul,one_mul,mul_comm]
  have hC : Continuous (fun x : ℝ => q.eval x) := q.continuous
  have hQ (s : I) : |q.eval (s:ℝ)| ≤ N :=
    le_csSup ((isCompact_Icc : IsCompact I).bddAbove_image hC.abs.continuousOn)
      ⟨_,s.property,rfl⟩
  have hB (s : I) : ‖f s‖ ≤ N := by
    unfold f p
    rw [Real.norm_eq_abs,Polynomial.eval_mul,Polynomial.eval_X,abs_mul,
      abs_of_nonneg s.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) s.property.2).trans (hQ s)
  have hN : 0 ≤ N := (norm_nonneg (f ⟨0,by simp [I]⟩)).trans (hB ⟨0,by simp [I]⟩)
  have hm : Measurable f := p.continuous.measurable.comp measurable_subtype_coe
  have hi : Integrable f m.variation :=
    Integrable.of_bound hm.aestronglyMeasurable N (ae_of_all _ hB)
  have hTV' : (m.variation univ).toReal ≤ 5 := by
    have h := ENNReal.toReal_mono (show (5:ℝ≥0∞) ≠ ⊤ by norm_num) hTV.le
    exact_mod_cast h
  have hInt : (∫ s : I, ‖f s‖ ∂m.variation) ≤ 5*N := by
    calc
      _ ≤ ∫ _ : I, N ∂m.variation := integral_mono hi.norm (integrable_const N) hB
      _ = (m.variation univ).toReal * N := by rw [integral_const,measureReal_def,smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTV' hN
  have hBound : ‖VectorMeasure.integral m f P‖ ≤ 5*N := by
    calc
      _ ≤ ‖P‖ * ∫ s : I, ‖f s‖ ∂m.variation :=
        VectorMeasure.norm_integral_le_integral_norm (B := P)
      _ ≤ 1 * (5*N) := mul_le_mul hP hInt (integral_nonneg fun _ => norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [original_huang_leading_mu₀_identity b (Polynomial.X*q) (by simp), add_sub_cancel_left]
  exact hBound

end WP.V5.Spectral.LeadingMeasure
