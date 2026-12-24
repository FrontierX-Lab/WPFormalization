import Papers.WP.Proof.HigherOrder.V5ExponentialPathZeroNorms

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma profile_bound_by_raw_path_sup (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M j : ℕ) (hM : 2 ≤ M) (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (σ1-σ0))
    (d : List ℕ) (hd : 1 ≤ d.length) (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
    ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ ≤
      pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum)*
        (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .profile).toReal := by
  have hap : 0 < a := ha.1
  have hdR : (0:ℝ) < d.length := by exact_mod_cast hd
  have hW : 0 < pathWeight M d.length j a := by unfold pathWeight;positivity
  have hden : 0 < pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum) :=
    mul_pos (pow_pos hW _) (Real.exp_pos _)
  have hsup : ENNReal.ofReal (‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖/
      (pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum))) ≤
        rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .profile :=
    le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le d (le_iSup_of_le hd (
      le_iSup_of_le z (le_iSup_of_le hz le_rfl)))))
  have he := ENNReal.toReal_mono (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM j .profile) hsup
  rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hden.le)] at he
  exact ((div_le_iff₀ hden).mp he).trans_eq (mul_comm _ _)

lemma cusp_bound_by_raw_path_sup (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M p j : ℕ) (hM : 2 ≤ M) (hp : 1 ≤ p) (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (σ1-σ0))
    (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
    ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖ ≤
      pathWeight M p j a^j*(rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .cusp).toReal := by
  have hap : 0 < a := ha.1
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hW : 0 < pathWeight M p j a := by unfold pathWeight;positivity
  have hden : 0 < pathWeight M p j a^j := pow_pos hW _
  have hsup : ENNReal.ofReal (‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖/
      pathWeight M p j a^j) ≤ rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .cusp :=
    le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le p (le_iSup_of_le hp (
      le_iSup_of_le z (le_iSup_of_le hz le_rfl)))))
  have he := ENNReal.toReal_mono (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM j .cusp) hsup
  rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hden.le)] at he
  exact ((div_le_iff₀ hden).mp he).trans_eq (mul_comm _ _)

lemma genus_bound_by_raw_path_sup (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M p j : ℕ) (hM : 2 ≤ M) (hp : 1 ≤ p) (a : ℝ) (ha : a ∈ Ioc (0:ℝ) (σ1-σ0))
    (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
    ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ ≤
      pathWeight M p j a^j*(max
        (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .genus).toReal
        (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .descent).toReal) := by
  have hap : 0 < a := ha.1
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hW : 0 < pathWeight M p j a := by unfold pathWeight;positivity
  have hden : 0 < pathWeight M p j a^j := pow_pos hW _
  by_cases hp1 : p = 1
  · subst p
    have hsup : ENNReal.ofReal (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖/
        pathWeight M 1 j a^j) ≤ rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .descent :=
      le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le z (le_iSup_of_le hz le_rfl)))
    have he := ENNReal.toReal_mono (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM j .descent) hsup
    rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hden.le)] at he
    exact ((div_le_iff₀ hden).mp he).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hden.le).trans_eq (mul_comm _ _))
  · have hp2 : 2 ≤ p := by omega
    have hsup : ENNReal.ofReal (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖/
        pathWeight M p j a^j) ≤ rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j .genus :=
      le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le p (le_iSup_of_le hp2 (
        le_iSup_of_le z (le_iSup_of_le hz le_rfl)))))
    have he := ENNReal.toReal_mono (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM j .genus) hsup
    rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hden.le)] at he
    exact ((div_le_iff₀ hden).mp he).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le).trans_eq (mul_comm _ _))

end WP.HigherOrder.V5
