import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The original real weak tests imply the same two integral equations for
complex tests and conjugated Sobolev coefficients. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace WP.V5.Spectral.OriginalWeakForm

open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- A compact smooth complex test times a locally integrable coefficient is integrable. -/
theorem complex_test_mul_integrable {O : Set Plane} (hO : IsOpen O)
    (φ : Plane → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφC : HasCompactSupport φ)
    (hφS : tsupport φ ⊆ O) (f : Plane → ℂ) (hf : LocallyIntegrableOn f O volume) :
    Integrable (fun p => f p * φ p) volume := by
  let t : TestFunction ⟨O,hO⟩ ℂ ⊤ := ⟨φ, hφ, hφC, hφS⟩
  simpa only [t, TestFunction.coe_mk, ContinuousLinearMap.mul_apply', mul_comm] using t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hf

private theorem complex_reconstruction_integral {O : Set Plane} (hO : IsOpen O)
    (φ : Plane → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφC : HasCompactSupport φ)
    (hφS : tsupport φ ⊆ O) (f : Plane → ℂ) (hf : LocallyIntegrableOn f O volume) :
    (∫ p, f p * φ p) = (∫ p, f p * ((φ p).re : ℂ)) +
      Complex.I * (∫ p, f p * ((φ p).im : ℂ)) := by
  let r := Complex.re ∘ φ
  let i := Complex.im ∘ φ
  have hr := Complex.reCLM.contDiff.comp hφ
  have hi := Complex.imCLM.contDiff.comp hφ
  have hr0 : Complex.re (0 : ℂ) = 0 := rfl
  have hi0 : Complex.im (0 : ℂ) = 0 := rfl
  have hrS : tsupport r ⊆ tsupport φ := tsupport_comp_subset hr0 φ
  have hiS : tsupport i ⊆ tsupport φ := tsupport_comp_subset hi0 φ
  have hrI := actual_test_mul_integrable hO r hr (hφC.comp_left hr0) (hrS.trans hφS) f hf
  have hiI := actual_test_mul_integrable hO i hi (hφC.comp_left hi0) (hiS.trans hφS) f hf
  change (∫ p, f p * φ p) = (∫ p, f p * (r p : ℂ)) + Complex.I * ∫ p, f p * (i p : ℂ)
  rw [← integral_const_mul, ← integral_add hrI (hiI.const_mul Complex.I)]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change f p * φ p = f p * ((φ p).re : ℂ) + Complex.I * (f p * ((φ p).im : ℂ))
    calc
      f p * φ p = f p * ((φ p).re + (φ p).im * Complex.I) :=
        congrArg (fun x : ℂ => f p * x) (Complex.re_add_im (φ p)).symm
      _ = _ := by ring

private theorem fderiv_re_im (v : Plane) {φ : Plane → ℂ} (hφ : Differentiable ℝ φ) (p : Plane) :
    fderiv ℝ (Complex.re ∘ φ) p v = (fderiv ℝ φ p v).re ∧
      fderiv ℝ (Complex.im ∘ φ) p v = (fderiv ℝ φ p v).im := by
  exact ⟨congrArg (fun T : Plane →L[ℝ] ℝ => T v)
      (Complex.reCLM.hasFDerivAt.comp p (hφ p).hasFDerivAt).fderiv,
    congrArg (fun T : Plane →L[ℝ] ℝ => T v)
      (Complex.imCLM.hasFDerivAt.comp p (hφ p).hasFDerivAt).fderiv⟩

private theorem weak_complex_formula_one {O : Set Plane} (hO : IsOpen O)
    (φ : Plane → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφC : HasCompactSupport φ)
    (hφS : tsupport φ ⊆ O) (f g : Plane → ℂ) (hf : LocallyIntegrableOn f O volume)
    (hg : LocallyIntegrableOn g O volume) (v : Plane)
    (hR : (∫ p, f p * (fderiv ℝ (Complex.re ∘ φ) p v : ℂ)) =
      -(∫ p, g p * ((φ p).re : ℂ)))
    (hI : (∫ p, f p * (fderiv ℝ (Complex.im ∘ φ) p v : ℂ)) =
      -(∫ p, g p * ((φ p).im : ℂ))) :
    (∫ p, f p * fderiv ℝ φ p v) = -(∫ p, g p * φ p) := by
  let d (p : Plane) := fderiv ℝ φ p v
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hE := complex_reconstruction_integral hO d hd (hφC.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hφS) f hf
  have hD (p : Plane) := fderiv_re_im v (hφ.differentiable (by simp)) p
  simp_rw [fun p => (hD p).1] at hR
  simp_rw [fun p => (hD p).2] at hI
  unfold d at hE
  rw [hE, complex_reconstruction_integral hO φ hφ hφC hφS g hg, hR, hI]
  ring

/-- The two original coordinate integration-by-parts formulas hold for complex tests. -/
theorem weakGradientOn_complex_formula {O : Set Plane} (hO : IsOpen O)
    {f gx gy : Plane → ℂ} (h : WeakGradientOn O f gx gy)
    (φ : Plane → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφC : HasCompactSupport φ)
    (hφS : tsupport φ ⊆ O) :
    (∫ p, f p * fderiv ℝ φ p (1, 0)) = -(∫ p, gx p * φ p) ∧
    (∫ p, f p * fderiv ℝ φ p (0, 1)) = -(∫ p, gy p * φ p) := by
  have hr0 : Complex.re (0 : ℂ) = 0 := rfl
  have hi0 : Complex.im (0 : ℂ) = 0 := rfl
  obtain ⟨hRX,hRY⟩ := weakGradientOn_full_formula h (Complex.re ∘ φ)
    (Complex.reCLM.contDiff.comp hφ) (hφC.comp_left hr0) ((tsupport_comp_subset hr0 φ).trans hφS)
  obtain ⟨hIX,hIY⟩ := weakGradientOn_full_formula h (Complex.im ∘ φ)
    (Complex.imCLM.contDiff.comp hφ) (hφC.comp_left hi0) ((tsupport_comp_subset hi0 φ).trans hφS)
  exact ⟨weak_complex_formula_one hO φ hφ hφC hφS f gx h.1 h.2.1 (1, 0) hRX hIX,
    weak_complex_formula_one hO φ hφ hφC hφS f gy h.1 h.2.2.1 (0, 1) hRY hIY⟩

/-- A locally integrable complex weak derivative commutes with conjugation. -/
theorem WeakGradientOn.conj {O : Set Plane} {f gx gy : Plane → ℂ} (h : WeakGradientOn O f gx gy) :
    WeakGradientOn O (fun p => conj (f p)) (fun p => conj (gx p)) (fun p => conj (gy p)) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨L.locallyIntegrableOn_comp h.1, L.locallyIntegrableOn_comp h.2.1,
    L.locallyIntegrableOn_comp h.2.2.1, ?_⟩
  intro φ hφ hφC hφS
  obtain ⟨hx, hy⟩ := h.2.2.2 φ hφ hφC hφS
  have hConj {v : Plane → ℝ} {q : Plane → ℂ} :
      (∫ p in O, conj (q p) * (v p : ℂ)) = conj (∫ p in O, q p * (v p : ℂ)) := by
    rw [← integral_conj]
    simp only [map_mul, Complex.conj_ofReal]
  constructor
  · rw [hConj, hx, map_neg, hConj]
  · rw [hConj, hy, map_neg, hConj]

end WP.V5.Spectral.OriginalWeakForm
