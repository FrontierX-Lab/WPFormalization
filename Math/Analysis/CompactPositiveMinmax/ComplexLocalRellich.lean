import Math.Analysis.CompactPositiveMinmax.LocalCompactMass

/-! The real compactness criterion applied to both components of a complex chart. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace WP.Analysis.CompactMinmax

private theorem compactSupport_sq_real {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ (f x) ^ 2) := by
  apply hf.mono'
  intro x hx
  exact subset_tsupport f (fun h ↦ hx (by simp [h]))

theorem integrable_sq_norm_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f : E → F} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) μ := by
  have hcD : HasCompactSupport (fderiv ℝ f) := hc.fderiv ℝ
  have hcNorm : HasCompactSupport (fun x ↦ ‖fderiv ℝ f x‖) := hcD.norm
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  exact (hd.norm.pow 2).integrable_of_hasCompactSupport (compactSupport_sq_real hcNorm)

set_option maxHeartbeats 1200000 in
-- The component proof elaborates the two L² integrals and their derivative comparison.
/-- Smooth complex chart functions with uniform mass and derivative bounds,
supported in one fixed Euclidean ball, have precompact complex L² mass. -/
theorem totallyBounded_of_complex_smooth_chart_energy {n : ℕ}
    (S : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) {R M Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hMass : ∀ u ∈ S, ‖u‖ ≤ M)
    (hChart : ∀ u ∈ S, ∃ f : EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiff ℝ 1 f ∧ tsupport f ⊆ closedBall 0 R ∧
      f =ᵐ[volume] (u : EuclideanSpace ℝ (Fin n) → ℂ) ∧
      (∫ z, ‖fderiv ℝ f z‖ ^ 2) ≤ Λ ^ 2) : TotallyBounded S := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let LC := Lp ℂ 2 μ
  let LR := Lp ℝ 2 μ
  let R₁ : LC →L[ℝ] LR := Complex.reCLM.compLpL 2 μ
  let I₁ : LC →L[ℝ] LR := Complex.imCLM.compLpL 2 μ
  let C₁ : LR →L[ℝ] LC := Complex.ofRealCLM.compLpL 2 μ
  have hRe : ‖Complex.reCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
    simpa only [ContinuousLinearMap.coe_coe, Complex.reCLM_apply, one_mul, Real.norm_eq_abs] using
      Complex.abs_re_le_norm z
  have hIm : ‖Complex.imCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
    simpa only [ContinuousLinearMap.coe_coe, Complex.imCLM_apply, one_mul, Real.norm_eq_abs] using
      Complex.abs_im_le_norm z
  have hPart (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
      TotallyBounded ((L.compLpL 2 μ) '' S) := by
    apply totallyBounded_of_smooth_chart_energy _ (R := R) (M := M) (Λ := Λ) hΛ
    · rintro _ ⟨u, hu, rfl⟩
      refine (L.norm_compLp_le u).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg u) hL).trans (hMass u hu)
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨f, hf, hfS, hAe, hfEnergy⟩ := hChart u hu
      let g := L ∘ f
      have hg : ContDiff ℝ 1 g := L.contDiff.comp hf
      have hgS : tsupport g ⊆ tsupport f := tsupport_comp_subset L.map_zero f
      have hgAe : g =ᵐ[μ] (L.compLpL 2 μ u : E → ℝ) := by
        filter_upwards [hAe, L.coeFn_compLpL u] with z hz he
        exact (congrArg L hz).trans he.symm
      have hfC : HasCompactSupport f :=
        (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport f) hfS
      have hgC : HasCompactSupport g := hfC.of_isClosed_subset (isClosed_tsupport g) hgS
      have hInt : Integrable (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) μ :=
        integrable_sq_norm_fderiv hf hfC
      have hgInt : Integrable (fun z ↦ ‖fderiv ℝ g z‖ ^ 2) μ :=
        integrable_sq_norm_fderiv hg hgC
      refine ⟨g, hg, hgS.trans hfS, hgAe, ?_⟩
      refine (integral_mono hgInt hInt (fun z ↦ ?_)).trans hfEnergy
      have hD := L.hasFDerivAt.comp z ((hf.differentiable (by simp) z).hasFDerivAt)
      rw [show fderiv ℝ g z = L.comp (fderiv ℝ f z) from hD.fderiv]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (L.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  let reconstruct (v : LR × LR) : LC := C₁ v.1 + Complex.I • C₁ v.2
  have hRec : UniformContinuous reconstruct :=
    (C₁.uniformContinuous.comp uniformContinuous_fst).add
      ((C₁.uniformContinuous.comp uniformContinuous_snd).const_smul Complex.I)
  have hReplace (u : LC) : reconstruct (R₁ u, I₁ u) = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (C₁ (R₁ u)) (Complex.I • (C₁ (I₁ u))),
      Lp.coeFn_smul Complex.I (C₁ (I₁ u)),
      Complex.ofRealCLM.coeFn_compLpL (R₁ u), Complex.ofRealCLM.coeFn_compLpL (I₁ u),
      Complex.reCLM.coeFn_compLpL u, Complex.imCLM.coeFn_compLpL u] with z hA hS hC hC' hR hI
    change (C₁ (R₁ u) + Complex.I • C₁ (I₁ u)) z = u z
    rw [hA, Pi.add_apply, hS, Pi.smul_apply, hC, hC', hR, hI]
    simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hR : TotallyBounded (R₁ '' S) := hPart Complex.reCLM hRe
  have hI : TotallyBounded (I₁ '' S) := hPart Complex.imCLM hIm
  let K := closure (R₁ '' S) ×ˢ closure (I₁ '' S)
  have hK : IsCompact K :=
    (hR.closure.isCompact_of_isClosed isClosed_closure).prod
      (hI.closure.isCompact_of_isClosed isClosed_closure)
  refine (hK.totallyBounded.image hRec).subset ?_
  intro u hu
  exact ⟨(R₁ u, I₁ u), ⟨subset_closure ⟨u, hu, rfl⟩, subset_closure ⟨u, hu, rfl⟩⟩,
    hReplace u⟩

end WP.Analysis.CompactMinmax
