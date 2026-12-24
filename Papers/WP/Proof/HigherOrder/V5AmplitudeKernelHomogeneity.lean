import Papers.WP.Proof.HigherOrder.V5KernelPolynomialRepresentation

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PositiveConvolution

lemma amplitude_kernel_homogeneity_proved (P : PsiTheory) :
    ∃ F : ℕ → List ℕ → KernelPolynomial,
      F 0 [0,0,0] = MvPolynomial.X 0 ∧
      F 1 [1] = MvPolynomial.C (1/8)*MvPolynomial.X 0 ∧
      F 1 [0] = MvPolynomial.C (1/8)*MvPolynomial.X 1 ∧
      ∀ (g : ℕ) (d : List ℕ), Stable g d.length → 1 ≤ d.length →
        BiHomogeneous (F g d) (complexity g d.length)
          (3*(g:ℤ)-3+(d.length:ℤ)-(d.sum:ℤ)) ∧
        (∀ Y ∈ Ico (0:ℝ) y₀,
          shifted P g d Y = evalKernel
            (fun l => realCoeff (fun z => (K Y z)⁻¹) l) (F g d)) ∧
        (∀ (a : ℝ) (v : ℕ → ℝ),
          evalKernel (fun l => a*v l) (F g d) =
            a^(complexity g d.length)*evalKernel v (F g d)) := by
  classical
  have hdefault (g : ℕ) (d : List ℕ) : ∃ F : KernelPolynomial,
      ∀ (_hs : Stable g d.length) (_hp : 1 ≤ d.length),
        BiHomogeneous F (complexity g d.length)
          (3*(g:ℤ)-3+(d.length:ℤ)-(d.sum:ℤ)) ∧
        ∀ Y ∈ Ico (0:ℝ) y₀, shifted P g d Y =
          evalKernel (fun l => realCoeff (fun z => (K Y z)⁻¹) l) F := by
    by_cases hv : Stable g d.length ∧ 1 ≤ d.length
    · by_cases hd : d.sum ≤ dimension g d.length
      · obtain ⟨F,hF,he⟩ := exists_unrescaled_amplitude_polynomial P g d hv.2 hv.1 hd
        exact ⟨F,fun _ _ => ⟨by simpa only [kernel_grade_as_signed g d hv.1 hd] using hF,he⟩⟩
      · refine ⟨0,fun _ _ => ⟨BiHomogeneous.zero _ _,?_⟩⟩
        intro Y hY
        simp only [map_zero]
        simp [shifted,hd]
    · exact ⟨0,fun hs hp => (hv ⟨hs,hp⟩).elim⟩
  choose F₀ hF₀ using hdefault
  let F : ℕ → List ℕ → KernelPolynomial := fun g d =>
    if g = 0 ∧ d = [0,0,0] then MvPolynomial.X 0 else
    if g = 1 ∧ d = [1] then MvPolynomial.C (1/8)*MvPolynomial.X 0 else
    if g = 1 ∧ d = [0] then MvPolynomial.C (1/8)*MvPolynomial.X 1 else F₀ g d
  refine ⟨F,by simp [F],by simp [F],by simp [F],?_⟩
  intro g d hs hp
  have he : BiHomogeneous (F g d) (complexity g d.length)
      (3*(g:ℤ)-3+(d.length:ℤ)-(d.sum:ℤ)) ∧
      ∀ Y ∈ Ico (0:ℝ) y₀, shifted P g d Y =
        evalKernel (fun l => realCoeff (fun z => (K Y z)⁻¹) l) (F g d) := by
    dsimp only [F]
    split_ifs with h0 h1 h2
    · rcases h0 with ⟨rfl,rfl⟩
      simpa [complexity] using (positive_kernel_base_representations P).1
    · rcases h1 with ⟨rfl,rfl⟩
      simpa [complexity] using (positive_kernel_base_representations P).2.1
    · rcases h2 with ⟨rfl,rfl⟩
      simpa [complexity] using (positive_kernel_base_representations P).2.2
    · exact hF₀ g d hs hp
  exact ⟨he.1,he.2,fun a v => homogeneous_eval_scale (F g d) _ he.1.1 a v⟩

end WP.HigherOrder.V5
