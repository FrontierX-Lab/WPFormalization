import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureIdentity

/-! The exact linear-test bound following the original signed measure identity. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

set_option maxHeartbeats 2000000 in
-- The linear bound combines the vector integral norm with the exact variation estimate.
/-- The original linear test has leading orbital value at most 6a in absolute value. -/
theorem original_huang_leading_linear_bound (b : HuangBump) :
    |huangLeadingOrbital (huangPolynomialTest b (Polynomial.X : Polynomial ℝ))| ≤
      6 * huangMultiplierA b := by
  let m := originalLeadingMu₀ b
  let I := Icc (0:ℝ) 1
  let P := (lsmul ℝ ℝ (E := ℝ)).flip
  have hA : 1 < huangMultiplierA b := CriticalCountProof.bump_multiplier_gt_one b
  have hTV : m.variation univ < 5 := original_leading_mu₀_variation_lt_five b
  have hFin : m.variation univ < ⊤ := hTV.trans_le le_top
  let : IsFiniteMeasure m.variation := ⟨hFin⟩
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound₂ zero_le_one
    intro x y
    change ‖y*x‖ ≤ 1 * ‖x‖ * ‖y‖
    rw [norm_mul,one_mul,mul_comm]
  have hB (s : I) : ‖(s:ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg s.property.1]
    exact s.property.2
  have hM : Measurable (fun s : I => (s:ℝ)) := measurable_subtype_coe
  have hI : Integrable (fun s : I => (s:ℝ)) m.variation :=
    Integrable.of_bound hM.aestronglyMeasurable 1 (ae_of_all _ hB)
  have hInt : (∫ s : I, ‖(s:ℝ)‖ ∂m.variation) ≤ (m.variation univ).toReal := by
    have h := integral_mono hI.norm (integrable_const (1:ℝ)) hB
    rwa [integral_const,smul_eq_mul,mul_one,measureReal_def] at h
  have hTV' : (m.variation univ).toReal ≤ 5 := by
    have h := ENNReal.toReal_mono (show (5:ℝ≥0∞) ≠ ⊤ by norm_num) hTV.le
    exact_mod_cast h
  have hJ : ‖VectorMeasure.integral m (fun s : I => (s:ℝ)) P‖ ≤ 5 := by
    calc
      _ ≤ ‖P‖ * ∫ s : I, ‖(s:ℝ)‖ ∂m.variation :=
        VectorMeasure.norm_integral_le_integral_norm (B := P)
      _ ≤ 1 * (m.variation univ).toReal :=
        mul_le_mul hP hInt (integral_nonneg (fun _ => norm_nonneg _)) zero_le_one
      _ ≤ 5 := by simpa only [one_mul] using hTV'
  rw [original_huang_leading_mu₀_identity b (Polynomial.X : Polynomial ℝ) (by simp)]
  simp only [Polynomial.eval_X]
  change |huangMultiplierA b + VectorMeasure.integral m (fun s : I => (s:ℝ)) P| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ((add_le_add (le_refl _) hJ).trans ?_)
  rw [Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hA)]
  linarith

end WP.V5.Spectral.LeadingMeasure
