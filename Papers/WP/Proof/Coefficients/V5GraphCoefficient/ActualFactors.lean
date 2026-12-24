import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity
import Papers.WP.Proof.Volumes.PositiveConvolutionAnalytic

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set Filter PositiveConvolution
open scoped Topology

lemma marked_positiveJets (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) :
    PositiveJets (iteratedDeriv p (Phi P g)) := by
  intro n
  have hn := shifted_zero_nonneg_nonempty P g (n + p) (by omega) 0 ⟨le_rfl,y₀_pos⟩
  refine ⟨⟨shifted P g (List.replicate (n + p) 0) 0,hn⟩,?_⟩
  rw [Analysis.iteratedDeriv_iteratedDeriv_eq,Phi_iteratedDeriv_zero]
  rfl

lemma marked_coefficient_eq (P : PsiTheory) (g p j : ℕ) :
    realCoeff (iteratedDeriv p (Phi P g)) j =
      shifted P g (List.replicate (j + p) 0) 0 / (j.factorial : ℝ) := by
  rw [realCoeff,coeff,Analysis.iteratedDeriv_iteratedDeriv_eq,Phi_iteratedDeriv_zero]
  norm_cast

lemma marked_coefficient_pos (P : PsiTheory) (g p j : ℕ) (hp : 1 ≤ p)
    (hs : Stable g (j + p)) : 0 < realCoeff (iteratedDeriv p (Phi P g)) j := by
  rw [marked_coefficient_eq]
  exact div_pos (shifted_zero_pos_nonempty P g (j + p) (by omega) hs 0 ⟨le_rfl,y₀_pos⟩)
    (by positivity)

lemma marked_real_positive (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx : x ∈ Ioo 0 xCritical) :
    0 < (iteratedDeriv p (Phi P g) (x : ℂ)).re := by
  have hseries := Complex.reCLM.hasSum (marked_generating_hasSum P g p (x : ℂ)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2))
  change HasSum (fun j => (coeff (iteratedDeriv p (Phi P g)) j * (x : ℂ)^j).re)
    (iteratedDeriv p (Phi P g) (x : ℂ)).re at hseries
  have hs : HasSum (fun j => realCoeff (iteratedDeriv p (Phi P g)) j * x^j)
      (iteratedDeriv p (Phi P g) (x : ℂ)).re := by
    simpa only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,realCoeff] using hseries
  have hnon (j : ℕ) : 0 ≤ realCoeff (iteratedDeriv p (Phi P g)) j * x^j :=
    mul_nonneg ((marked_positiveJets P g p hp).coefficient_nonneg j).1 (pow_nonneg hx.1.le j)
  have hle := hs.summable.le_tsum 3 (fun j _ => hnon j)
  rw [hs.tsum_eq] at hle
  exact (mul_pos (marked_coefficient_pos P g p 3 hp (by unfold Stable; omega))
    (pow_pos hx.1 3)).trans_le hle

lemma residual_positiveJets (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) :
    PositiveJets (convolutionR P g p) := by
  by_cases hs : Stable g p
  · exact convolutionR_positiveJets P g p hp hs
  · have hh : complexity g p = 0 := by unfold Stable at hs; unfold complexity; omega
    have he : convolutionR P g p = iteratedDeriv p (Phi P g) := by
      funext z
      simp only [convolutionR,hh,pow_zero,div_one]
    rw [he]
    exact marked_positiveJets P g p hp

lemma residual_real_value (P : PsiTheory) (g p : ℕ) (x : ℝ)
    (hx : x ∈ Ioo 0 xCritical) :
    convolutionR P g p (x : ℂ) = Complex.ofReal
      ((iteratedDeriv p (Phi P g) (x : ℂ)).re / (a (inverseY x))⁻¹^(complexity g p)) := by
  have he : iteratedDeriv p (Phi P g) (x : ℂ) =
      Complex.ofReal (iteratedDeriv p (Phi P g) (x : ℂ)).re := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using
        Phi_iteratedDeriv_real P g p x (by simpa only [abs_of_pos hx.1] using hx.2)
  rw [convolutionR,he,show universalV P (x : ℂ) =
    Complex.ofReal ((a (inverseY x))⁻¹) from planarThird_ofReal P x ⟨hx.1.le,hx.2⟩,
    ← Complex.ofReal_pow,← Complex.ofReal_div]
  simp only [Complex.ofReal_re]

lemma residual_positive_real (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx : x ∈ Ioo 0 xCritical) :
    0 < (convolutionR P g p (x : ℂ)).re ∧ (convolutionR P g p (x : ℂ)).im = 0 := by
  rw [residual_real_value P g p x hx,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨div_pos (marked_real_positive P g p hp x hx) ?_,rfl⟩
  exact pow_pos (inv_pos.mpr (a_pos _ (inverseY_branch x ⟨hx.1.le,hx.2⟩).1)) _

lemma marked_exact_factorization (P : PsiTheory) (g p : ℕ)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    iteratedDeriv p (Phi P g) z = universalV P z^(complexity g p) * convolutionR P g p z := by
  have hV : universalV P z ≠ 0 := planar_third_ne_zero P z hz
  rw [convolutionR]
  field_simp

end WP.V5.Stage1.GraphCoefficient
