import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ConstantWeakEnergy

/-! The weak product rule for genuine smooth cutoffs, including lifts of
cutoff functions from the actual bordered domain quotient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

private theorem locallyIntegrableOn_mul_continuous_real {Ω : Set Plane}
    (hΩ : IsOpen Ω) {f : Plane → ℂ} {q : Plane → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hq : Continuous q) :
    LocallyIntegrableOn (fun p => f p * (q p : ℂ)) Ω volume :=
  hf.mul_continuousOn (Complex.continuous_ofReal.comp hq).continuousOn hΩ.isLocallyClosed

private theorem cutoff_directional_formula {Ω : Set Plane}
    (hΩ : IsOpen Ω) {f g : Plane → ℂ}
    (hf : LocallyIntegrableOn f Ω volume) (hg : LocallyIntegrableOn g Ω volume)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (v : Plane)
    (hweak : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, f p * (fderiv ℝ φ p v : ℂ)) = -(∫ p, g p * (φ p : ℂ)))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ p in Ω, (f p * (q p : ℂ)) * (fderiv ℝ φ p v : ℂ)) =
      -(∫ p in Ω, (g p * (q p : ℂ) + f p * (fderiv ℝ q p v : ℂ)) * (φ p : ℂ)) := by
  let ψ : Plane → ℝ := q * φ
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hq.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψs : tsupport ψ ⊆ Ω := tsupport_mul_subset_right.trans hφs
  have hDφ : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ φ p v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hDq : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ q p v) :=
    (hq.fderiv_right (by simp)).clm_apply contDiff_const
  have hDφs : tsupport (fun p => fderiv ℝ φ p v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans hφs
  have hI₁ : Integrable (fun p => (f p * (q p : ℂ)) * (fderiv ℝ φ p v : ℂ)) volume :=
    actual_test_mul_integrable hΩ _ hDφ (hφc.fderiv_apply ℝ v) hDφs _
      (locallyIntegrableOn_mul_continuous_real hΩ hf hq.continuous)
  have hI₂ : Integrable (fun p => (f p * (fderiv ℝ q p v : ℂ)) * (φ p : ℂ)) volume :=
    actual_test_mul_integrable hΩ φ hφ hφc hφs _
      (locallyIntegrableOn_mul_continuous_real hΩ hf hDq.continuous)
  have hI₃ : Integrable (fun p => (g p * (q p : ℂ)) * (φ p : ℂ)) volume :=
    actual_test_mul_integrable hΩ φ hφ hφc hφs _
      (locallyIntegrableOn_mul_continuous_real hΩ hg hq.continuous)
  have htest := hweak ψ hψ hψc hψs
  have htestL :
      (∫ p, f p * (fderiv ℝ ψ p v : ℂ)) =
        (∫ p, (f p * (q p : ℂ)) * (fderiv ℝ φ p v : ℂ)) +
          ∫ p, (f p * (fderiv ℝ q p v : ℂ)) * (φ p : ℂ) := by
    rw [← integral_add hI₁ hI₂]
    apply integral_congr_ae
    filter_upwards with p
    rw [show fderiv ℝ ψ p v = q p * fderiv ℝ φ p v + φ p * fderiv ℝ q p v by
      simp only [ψ, fderiv_mul (hq.differentiable (by simp) p)
        (hφ.differentiable (by simp) p), add_apply, smul_apply, smul_eq_mul]]
    push_cast
    ring
  have htestR : (∫ p, g p * (ψ p : ℂ)) = (∫ p, (g p * (q p : ℂ)) * (φ p : ℂ)) := by
    apply integral_congr_ae
    filter_upwards with p
    simp only [ψ, Pi.mul_apply, Complex.ofReal_mul, mul_assoc]
  rw [htestL, htestR] at htest
  rw [actual_test_mul_integral_full Ω _ hDφs, actual_test_mul_integral_full Ω φ hφs]
  simp only [add_mul]
  rw [integral_add hI₃ hI₂]
  linear_combination htest

/-- Distributional differentiation of a smooth real multiplier on the
original open test domain. -/
theorem weakGradient_mul_smooth_cutoff {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f gx gy : Plane → ℂ} (hf : WeakGradientOn Ω f gx gy)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    WeakGradientOn Ω (fun p => f p * (q p : ℂ))
      (fun p => gx p * (q p : ℂ) + f p * (testX q p : ℂ))
      (fun p => gy p * (q p : ℂ) + f p * (testY q p : ℂ)) := by
  have hqD (v : Plane) : Continuous (fun p => fderiv ℝ q p v) := by
    have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ q p v) :=
      (hq.fderiv_right (by simp)).clm_apply contDiff_const
    exact hv.continuous
  refine ⟨locallyIntegrableOn_mul_continuous_real hΩ hf.1 hq.continuous,
    (locallyIntegrableOn_mul_continuous_real hΩ hf.2.1 hq.continuous).add
      (locallyIntegrableOn_mul_continuous_real hΩ hf.1 (hqD (1, 0))),
    (locallyIntegrableOn_mul_continuous_real hΩ hf.2.2.1 hq.continuous).add
      (locallyIntegrableOn_mul_continuous_real hΩ hf.1 (hqD (0, 1))), ?_⟩
  intro φ hφ hφc hφs
  exact ⟨cutoff_directional_formula hΩ hf.1 hf.2.1 q hq (1, 0)
      (fun ψ hψ hc hs => (weakGradientOn_full_formula hf ψ hψ hc hs).1) φ hφ hφc hφs,
    cutoff_directional_formula hΩ hf.1 hf.2.2.1 q hq (0, 1)
      (fun ψ hψ hc hs => (weakGradientOn_full_formula hf ψ hψ hc hs).2) φ hφ hφc hφs⟩

/-- If the multiplier is the actual lift of a quotient cutoff, the product
rule supplies a gradient of the quotient product on the original domain. -/
theorem domain_weakGradient_mul_smooth_cutoff
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hI : (interior C).Nonempty)
    {f : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (hf : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy)
    (χ : Space Γ C → ℝ) (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hχ : ∀ p ∈ planeInterior C, ∀ hp : 0 < p.2,
      q p = χ (projection Γ C (basePoint C hI) ⟨⟨p.1, p.2⟩, hp⟩)) :
    WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (fun x => f x * (χ x : ℂ)))
      (fun p => gx p * (q p : ℂ) + domainPlaneLift Γ C hI f p * (testX q p : ℂ))
      (fun p => gy p * (q p : ℂ) + domainPlaneLift Γ C hI f p * (testY q p : ℂ)) := by
  have hΩ := planeInterior_isOpen C
  apply weakGradientOn_congr hΩ.measurableSet (weakGradient_mul_smooth_cutoff hΩ hf q hq)
  intro p hp
  have hpos : 0 < p.2 := hp.choose
  dsimp only
  rw [hχ p hp hpos]
  simp [domainPlaneLift, hpos]

end WP.Spectral.RelativeGeodesic
