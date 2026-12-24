import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AffineChartMeasure

/-! Fixed smooth physical bumps satisfy the Fourier localization bounds
on every positive-height closed affine square. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

/-- The genuine affine chart coefficients and both first derivatives
have uniform finite bounds on the compact physical square. -/
theorem exists_actual_square_smooth_cutoff_bounds
    (c : ℂ) (δ : ℝ)
    (hHeight : ∀ z ∈ affinePhysicalSquare c δ '' (Icc 0 1 ×ˢ Icc 0 1), 0 < z.im)
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) :
    ∃ (M : ℝ) (M₀ : ℝ≥0),
      (∀ z ∈ physicalHalfOpenSquare c δ, ‖η z‖ ≤ (M₀ : ℝ)) ∧
      (let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
       ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z + k * Laplacian.laplacian η z‖ ≤ M ∧
         ‖-(k * η z * ((z.im : ℂ)^2)⁻¹)‖ ≤ M ∧
         ‖(2*k)*chartDirectionalDerivative 1 η z‖ ≤ M ∧
         ‖(2*k)*chartDirectionalDerivative Complex.I η z‖ ≤ M) := by
  let S := affinePhysicalSquare c δ '' (Icc 0 1 ×ˢ Icc 0 1)
  let k : ℂ := (-((2 * Real.pi : ℂ) ^ 2)⁻¹) * (δ ^ 2 : ℝ)
  have hAffine : Continuous (affinePhysicalSquare c δ) := by
    unfold affinePhysicalSquare
    fun_prop
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image hAffine
  have hSub : physicalHalfOpenSquare c δ ⊆ S :=
    image_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hLap : Continuous (Laplacian.laplacian η) :=
    continuous_chart_laplacian (hη.of_le (by simp))
  have hDer (a : ℂ) : Continuous (chartDirectionalDerivative a η) := by
    have hF : ContDiff ℝ 2 η := hη.of_le (by simp)
    exact (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hV : Continuous (fun z : ℂ => (z.im : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp Complex.continuous_im).pow 2
  have hInv : ContinuousOn (fun z : ℂ => ((z.im : ℂ) ^ 2)⁻¹) S :=
    hV.continuousOn.inv₀ (fun z hz => pow_ne_zero 2
      (Complex.ofReal_ne_zero.mpr (hHeight z hz).ne'))
  have h₁ : ContinuousOn (fun z => η z + k * Laplacian.laplacian η z) S :=
    (hη.continuous.add (continuous_const.mul hLap)).continuousOn
  have h₂ : ContinuousOn (fun z : ℂ => -(k * η z * ((z.im : ℂ)^2)⁻¹)) S :=
    (((continuous_const (y := k)).mul hη.continuous).continuousOn.mul hInv).neg
  have h₃ (a : ℂ) : ContinuousOn (fun z => (2*k)*chartDirectionalDerivative a η z) S :=
    ((continuous_const.mul (hDer a))).continuousOn
  obtain ⟨C₀,h₀⟩ := hS.exists_bound_of_continuousOn hη.continuous.continuousOn
  obtain ⟨C₁,hC₁⟩ := hS.exists_bound_of_continuousOn h₁
  obtain ⟨C₂,hC₂⟩ := hS.exists_bound_of_continuousOn h₂
  obtain ⟨C₃,hC₃⟩ := hS.exists_bound_of_continuousOn (h₃ 1)
  obtain ⟨C₄,hC₄⟩ := hS.exists_bound_of_continuousOn (h₃ Complex.I)
  let M₀ := Real.toNNReal (max C₀ 0)
  let M₁ := max C₁ C₂
  let M₂ := max C₃ C₄
  refine ⟨max M₁ M₂,M₀,?_,?_⟩
  · intro z hz
    rw [show (M₀ : ℝ) = max C₀ 0 from Real.coe_toNNReal _ (le_max_right _ _)]
    exact (h₀ z (hSub hz)).trans (le_max_left _ _)
  · exact fun z hz =>
      ⟨(hC₁ z (hSub hz)).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hC₂ z (hSub hz)).trans ((le_max_right _ _).trans (le_max_left _ _)),
        (hC₃ z (hSub hz)).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hC₄ z (hSub hz)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end WP.V5.Spectral.SchulzeExact
