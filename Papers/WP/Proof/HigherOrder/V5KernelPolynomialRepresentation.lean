import Papers.WP.Proof.Intersection.PositiveKernelPolynomial

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PositiveConvolution

lemma unrescaled_kernel_of_normalized (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (F : KernelPolynomial)
    (hF : BiHomogeneous F (complexity g d.length) (deficit g d : ℤ))
    (he : ∀ Y ∈ Icc (0 : ℝ) y₀, evalKernel (theta Y) F = normalized P g d Y) :
    ∀ Y ∈ Ico (0 : ℝ) y₀,
      shifted P g d Y = evalKernel (fun l => realCoeff (fun z => (K Y z)⁻¹) l) F := by
  intro Y hY
  have hn := he Y ⟨hY.1,hY.2.le⟩
  have hker : (fun l => (Analysis.kInverseCoeff l Y).re) =
      (fun l => a Y*realCoeff (fun z => (K Y z)⁻¹) l) := by
    funext l
    unfold Analysis.kInverseCoeff
    rw [derivX_ofReal]
    simp [Complex.mul_re,realCoeff]
  have ht : theta Y = (fun l => (r Y)^l*(Analysis.kInverseCoeff l Y).re) := by
    funext l
    exact theta_rescaled_kInverse Y hY l
  rw [ht,weighted_eval_scale F (deficit g d) hF.2,hker,
    homogeneous_eval_scale F (complexity g d.length) hF.1,
    normalized,ite_eq_right (ne_of_lt hY.2)] at hn
  have ha := pow_ne_zero (complexity g d.length) (a_pos Y hY).ne'
  have hr := pow_ne_zero (deficit g d) (r_pos Y hY).ne'
  apply (mul_left_cancel₀ ha)
  apply (mul_left_cancel₀ hr)
  convert hn.symm using 1
  ring

lemma kernel_grade_as_signed (g : ℕ) (d : List ℕ) (hs : Stable g d.length)
    (hd : d.sum ≤ dimension g d.length) :
    (deficit g d : ℤ) = 3*(g : ℤ)-3+(d.length : ℤ)-(d.sum : ℤ) := by
  rw [deficit,Nat.cast_sub hd,dimension_cast_of_stable g d.length hs]

lemma positive_kernel_base_representations (P : PsiTheory) :
    (BiHomogeneous (MvPolynomial.X 0 : KernelPolynomial) 1 0 ∧
      ∀ Y ∈ Ico (0 : ℝ) y₀, shifted P 0 [0,0,0] Y =
        evalKernel (fun l => realCoeff (fun z => (K Y z)⁻¹) l) (MvPolynomial.X 0)) ∧
    (BiHomogeneous (MvPolynomial.C (1/8)*MvPolynomial.X 0 : KernelPolynomial) 1 0 ∧
      ∀ Y ∈ Ico (0 : ℝ) y₀, shifted P 1 [1] Y =
        evalKernel (fun l => realCoeff (fun z => (K Y z)⁻¹) l)
          (MvPolynomial.C (1/8)*MvPolynomial.X 0)) ∧
    (BiHomogeneous (MvPolynomial.C (1/8)*MvPolynomial.X 1 : KernelPolynomial) 1 1 ∧
      ∀ Y ∈ Ico (0 : ℝ) y₀, shifted P 1 [0] Y =
        evalKernel (fun l => realCoeff (fun z => (K Y z)⁻¹) l)
          (MvPolynomial.C (1/8)*MvPolynomial.X 1)) := by
  have h0 : BiHomogeneous (MvPolynomial.X 0 : KernelPolynomial) 1 0 := BiHomogeneous.X 0
  have h1 : BiHomogeneous (MvPolynomial.C (1/8)*MvPolynomial.X 0 : KernelPolynomial) 1 0 := h0.C_mul (1/8)
  have h2 : BiHomogeneous (MvPolynomial.C (1/8)*MvPolynomial.X 1 : KernelPolynomial) 1 1 :=
    (BiHomogeneous.X 1).C_mul (1/8)
  refine ⟨⟨h0,?_⟩,⟨h1,?_⟩,⟨h2,?_⟩⟩
  · apply unrescaled_kernel_of_normalized P 0 [0,0,0] (MvPolynomial.X 0)

    · simpa [complexity,deficit,dimension] using h0
    · intro Y hY
      rw [evalKernel_X,Analysis.theta_zero_closed Y hY,(initial_amplitudes P Y hY).1]
  · apply unrescaled_kernel_of_normalized P 1 [1] (MvPolynomial.C (1/8)*MvPolynomial.X 0)

    · simpa [complexity,deficit,dimension] using h1
    · intro Y hY
      rw [map_mul,evalKernel_C,evalKernel_X,
        Analysis.theta_zero_closed Y hY,(initial_amplitudes P Y hY).2.1]
      norm_num
  · apply unrescaled_kernel_of_normalized P 1 [0] (MvPolynomial.C (1/8)*MvPolynomial.X 1)

    · simpa [complexity,deficit,dimension] using h2
    · intro Y hY
      rw [map_mul,evalKernel_C,evalKernel_X,
        (initial_amplitudes P Y hY).2.2]
      norm_num
      ring

end WP.HigherOrder.V5
