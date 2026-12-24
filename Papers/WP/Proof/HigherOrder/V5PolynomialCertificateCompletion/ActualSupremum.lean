import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.LossTails

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem descent_norm_le_representative (P : PsiTheory) (Ω : Set ℂ) (M : ℕ)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (j : ℕ) (z : ℂ) (hz : z ∈ Ω) :
    ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖ ≤
      scalarOrderWeight (M : ℝ) j 1^(2*j)*PowerSeries.coeff j (a .descent) := by
  have hden : 0 < scalarOrderWeight (M : ℝ) j 1^(2*j) := by
    unfold scalarOrderWeight
    positivity
  have hpoint : ENNReal.ofReal
      (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖ /
        scalarOrderWeight (M : ℝ) j 1^(2*j)) ≤ rawCoefficientSup P Ω M j .descent :=
    le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  have hh := ENNReal.toReal_mono (ha .descent j).1 hpoint
  rw [← (ha .descent j).2.2, ENNReal.toReal_ofReal (ha .descent j).2.1,
    ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hden.le)] at hh
  exact ((div_le_iff₀ hden).mp hh).trans_eq (mul_comm _ _)

theorem barGenus_nonnegative (P : PsiTheory) (Ω : Set ℂ) (M : ℕ) (a : FourSeries)
    (ha : RepresentsCoefficientSup P Ω M a) :
    ∀ j, 0 ≤ PowerSeries.coeff j (barGenus a) := by
  intro j
  simp only [barGenus, PowerSeries.coeff_mk]
  exact (ha .genus j).2.1.trans (le_max_left _ _)

theorem barGenus_constant (a : FourSeries)
    (hconst : ∀ row, PowerSeries.constantCoeff (a row) = 1) :
    PowerSeries.constantCoeff (barGenus a) = 1 := by
  simp only [barGenus, PowerSeries.constantCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff,
    hconst, max_self]

theorem genus_norm_le_bar (P : PsiTheory) (Ω : Set ℂ) (M : ℕ)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (j p : ℕ) (hp : 1 ≤ p) (z : ℂ) (hz : z ∈ Ω) :
    ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ ≤
      scalarOrderWeight (M : ℝ) j p^(2*j)*PowerSeries.coeff j (barGenus a) := by
  have hw : 0 ≤ scalarOrderWeight (M : ℝ) j p^(2*j) := by
    unfold scalarOrderWeight
    positivity
  simp only [barGenus, PowerSeries.coeff_mk]
  by_cases hp1 : p=1
  · subst p
    exact (descent_norm_le_representative P Ω M a ha j z hz).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hw)
  · exact (genus_norm_le_representative P Ω M a ha j p (by omega) z hz).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hw)

end WP.V5.PolynomialCertificate.Completion
