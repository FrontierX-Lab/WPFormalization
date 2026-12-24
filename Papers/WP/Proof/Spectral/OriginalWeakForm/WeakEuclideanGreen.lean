import Papers.WP.Proof.Spectral.OriginalWeakForm.WeakComplexTests
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.EuclideanGreen

/-! Compactly supported Euclidean Green's formula with the first argument
an ordinary weak gradient of the original upper-plane coordinate lift. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set InnerProductSpace
open scoped Laplacian ComplexConjugate

namespace WP.V5.Spectral.OriginalWeakForm

open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The ordinary first directional derivative of a scalar field. -/
def weakFormDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℂ) (p : E) : ℂ := fderiv ℝ f p v

theorem contDiff_weakFormDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) {g : E → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (weakFormDerivative v g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

/-- The usual Euclidean Laplacian in the two exact original plane coordinates. -/
def realCoordinateLaplacian (g : Plane → ℂ) : Plane → ℂ :=
  weakFormDerivative (1, 0) (weakFormDerivative (1, 0) g) +
  weakFormDerivative (0, 1) (weakFormDerivative (0, 1) g)

private theorem complex_laplacian_eq_directional {g : ℂ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : ℂ) :
    Δ g z = weakFormDerivative 1 (weakFormDerivative 1 g) z +
      weakFormDerivative Complex.I (weakFormDerivative Complex.I g) z := by
  have hD (v : ℂ) : weakFormDerivative v (weakFormDerivative v g) z =
      iteratedFDeriv ℝ 2 g z ![v,v] := by
    let A : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
    have h := A.hasFDerivAt.comp z
      (((contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) z).hasFDerivAt)
    change fderiv ℝ (A ∘ fderiv ℝ g) z v = _
    rw [h.fderiv, ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply]
    rfl
  rw [laplacian_eq_iteratedFDeriv_complexPlane, hD, hD]

private theorem weakFormDerivative_pullback {g : ℂ → ℂ} (hg : Differentiable ℝ g) (v : Plane) :
    weakFormDerivative v (g ∘ Complex.equivRealProdCLM.symm) =
      weakFormDerivative (Complex.equivRealProdCLM.symm v) g ∘ Complex.equivRealProdCLM.symm := by
  funext p
  exact congrArg (fun D : Plane →L[ℝ] ℂ => D v)
    ((hg (Complex.equivRealProdCLM.symm p)).hasFDerivAt.comp p
      Complex.equivRealProdCLM.symm.hasFDerivAt).fderiv

/-- Match the true Euclidean complex Laplacian used by the actual differential graph. -/
theorem realCoordinateLaplacian_pullback {g : ℂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    realCoordinateLaplacian (g ∘ Complex.equivRealProdCLM.symm) = Δ g ∘ Complex.equivRealProdCLM.symm := by
  funext p
  unfold realCoordinateLaplacian
  have h₁ : Complex.equivRealProdCLM.symm (1, 0) = (1 : ℂ) := rfl
  have h₂ : Complex.equivRealProdCLM.symm (0, 1) = Complex.I := rfl
  simp only [Pi.add_apply, weakFormDerivative_pullback (hg.differentiable (by simp)), h₁, h₂]
  rw [weakFormDerivative_pullback ((contDiff_weakFormDerivative 1 hg).differentiable (by simp)),
    weakFormDerivative_pullback ((contDiff_weakFormDerivative Complex.I hg).differentiable (by simp))]
  simp only [Function.comp_apply, h₁, h₂]
  exact (complex_laplacian_eq_directional hg _).symm

/-- Product cutoff Green's identity for the original weak derivatives. -/
theorem weak_euclidean_compact_green {O : Set Plane} (hO : IsOpen O)
    {f gx gy : Plane → ℂ} (hw : WeakGradientOn O f gx gy)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχC : HasCompactSupport χ)
    (hχS : tsupport χ ⊆ O) (G : Plane → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGC : HasCompactSupport G) :
    (∫ p, conj (f p * (χ p : ℂ)) * (-realCoordinateLaplacian G p)) =
      ∫ p, conj (gx p * (χ p : ℂ) + f p * (testX χ p : ℂ)) * weakFormDerivative (1,0) G p +
        conj (gy p * (χ p : ℂ) + f p * (testY χ p : ℂ)) * weakFormDerivative (0,1) G p := by
  let U p := conj (f p * (χ p : ℂ))
  let X p := conj (gx p * (χ p : ℂ) + f p * (testX χ p : ℂ))
  let Y p := conj (gy p * (χ p : ℂ) + f p * (testY χ p : ℂ))
  have hW : WeakGradientOn univ U X Y := WeakGradientOn.conj
    (weakGradientOn_smooth_compact_mul hO hw χ hχ hχC hχS)
  let dx := weakFormDerivative (1,0) G
  let dy := weakFormDerivative (0,1) G
  have hdx := contDiff_weakFormDerivative (1,0) hG
  have hdy := contDiff_weakFormDerivative (0,1) hG
  have hdxC := hGC.fderiv_apply ℝ (1,0)
  have hdyC := hGC.fderiv_apply ℝ (0,1)
  have hx := (weakGradientOn_complex_formula isOpen_univ hW dx hdx hdxC (subset_univ _)).1
  have hy := (weakGradientOn_complex_formula isOpen_univ hW dy hdy hdyC (subset_univ _)).2
  have hIx (v : Plane) (dv : Plane → ℂ) (hdv : ContDiff ℝ (⊤ : ℕ∞) dv)
      (hdvC : HasCompactSupport dv) : Integrable (fun p => U p * fderiv ℝ dv p v) :=
    complex_test_mul_integrable isOpen_univ _ (contDiff_weakFormDerivative v hdv)
      (hdvC.fderiv_apply ℝ v) (subset_univ _) U hW.1
  have hX := complex_test_mul_integrable isOpen_univ dx hdx hdxC (subset_univ _) X hW.2.1
  have hY := complex_test_mul_integrable isOpen_univ dy hdy hdyC (subset_univ _) Y hW.2.2.1
  change (∫ p, U p * (-realCoordinateLaplacian G p)) = ∫ p, X p * dx p + Y p * dy p
  simp only [realCoordinateLaplacian, Pi.add_apply, mul_neg, mul_add,
    weakFormDerivative] at hx hy ⊢
  rw [integral_neg, integral_add (hIx _ dx hdx hdxC) (hIx _ dy hdy hdyC), hx, hy,
    integral_add hX hY]
  ring

end WP.V5.Spectral.OriginalWeakForm
