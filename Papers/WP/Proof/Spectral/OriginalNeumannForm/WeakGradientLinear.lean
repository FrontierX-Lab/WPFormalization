import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.DomainRepresentative
import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing

/-! Linear structure of the original distributional gradient, with the
actual test class and localized integrability preserved. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The original weak-gradient equations are stable under addition. -/
theorem weakGradient_add {O : Set Plane} (hO : IsOpen O)
    {f g fx fy gx gy : Plane → ℂ} (hf : WeakGradientOn O f fx fy) (hg : WeakGradientOn O g gx gy) :
    WeakGradientOn O (f + g) (fx + gx) (fy + gy) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, ?_⟩
  intro φ hφ hφC hφS
  have hD (v : Plane) : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ φ p v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hDI (v : Plane) (F : Plane → ℂ) (hF : LocallyIntegrableOn F O volume) :
      Integrable (fun p => F p * (fderiv ℝ φ p v : ℂ)) (volume.restrict O) :=
    (actual_test_mul_integrable hO _ (hD v) (hφC.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hφS) F hF).restrict
  have hI (F : Plane → ℂ) (hF : LocallyIntegrableOn F O volume) :
      Integrable (fun p => F p * (φ p : ℂ)) (volume.restrict O) :=
    (actual_test_mul_integrable hO φ hφ hφC hφS F hF).restrict
  have hfE := hf.2.2.2 φ hφ hφC hφS
  have hgE := hg.2.2.2 φ hφ hφC hφS
  rcases hfE with ⟨hfx,hfy⟩
  rcases hgE with ⟨hgx,hgy⟩
  simp only [Pi.add_apply, testX, testY, add_mul] at hfx hfy hgx hgy ⊢
  constructor
  · rw [integral_add (hDI (1, 0) f hf.1) (hDI (1, 0) g hg.1), hfx,hgx,
      integral_add (hI fx hf.2.1) (hI gx hg.2.1)]
    ring
  · rw [integral_add (hDI (0, 1) f hf.1) (hDI (0, 1) g hg.1), hfy,hgy,
      integral_add (hI fy hf.2.2.1) (hI gy hg.2.2.1)]
    ring

/-- Complex scalar multiplication preserves the actual weak-gradient equations. -/
theorem weakGradient_smul {O : Set Plane} {f gx gy : Plane → ℂ}
    (h : WeakGradientOn O f gx gy) (a : ℂ) : WeakGradientOn O (a • f) (a • gx) (a • gy) := by
  refine ⟨h.1.smul a, h.2.1.smul a, h.2.2.1.smul a, ?_⟩
  intro φ hφ hφC hφS
  obtain ⟨hx,hy⟩ := h.2.2.2 φ hφ hφC hφS
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hx,hy,mul_neg]
  simp

/-- The zero function has its literal zero weak gradient. -/
theorem weakGradient_zero (O : Set Plane) : WeakGradientOn O 0 0 0 := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
  intro φ hφ hφC hφS
  simp

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hI : (interior C).Nonempty)

@[simp] theorem domainPlaneLift_zero : domainPlaneLift Γ C hI 0 = 0 := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [domainPlaneLift,hp]

theorem domainPlaneLift_add (u v : Space Γ C → ℂ) :
    domainPlaneLift Γ C hI (u + v) = domainPlaneLift Γ C hI u + domainPlaneLift Γ C hI v := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [domainPlaneLift,hp]

theorem domainPlaneLift_smul (a : ℂ) (u : Space Γ C → ℂ) :
    domainPlaneLift Γ C hI (a • u) = a • domainPlaneLift Γ C hI u := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [domainPlaneLift,hp]

end WP.V5.Spectral.OriginalNeumannForm
