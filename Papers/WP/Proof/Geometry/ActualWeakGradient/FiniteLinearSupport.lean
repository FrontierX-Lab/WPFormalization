import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing

/-! Finite weak-gradient linearity and locality, for actual disjoint
Dirichlet trial supports, including weak functions across seams. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets

private theorem compact_smooth_test_mul_integrableOn
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℂ} (hf : LocallyIntegrableOn f U volume)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    IntegrableOn (fun p => f p*(φ p:ℂ)) U volume := by
  let test : TestFunction ⟨U,hU⟩ ℝ ⊤ := ⟨φ,hφ,hc,hs⟩
  have h := (test.integrable_smul hf).integrableOn (s:=U)
  change IntegrableOn (fun p => φ p • f p) U volume at h
  simpa only [Complex.real_smul,mul_comm] using h

private theorem compact_smooth_test_deriv_mul_integrableOn
    {U : Set Plane} (hU : IsOpen U) {f : Plane → ℂ} (hf : LocallyIntegrableOn f U volume)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (v : Plane) :
    IntegrableOn (fun p => f p*(fderiv ℝ φ p v:ℂ)) U volume :=
  compact_smooth_test_mul_integrableOn hU hf _ ((hφ.fderiv_right (by simp)).clm_apply contDiff_const)
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)

/-- Addition is literal in both weak derivatives, on the same test set. -/
theorem weak_gradient_add {U : Set Plane} (hU : IsOpen U)
    {f fx fy g gx gy : Plane → ℂ}
    (hF : WeakGradientOn U f fx fy) (hG : WeakGradientOn U g gx gy) :
    WeakGradientOn U (f+g) (fx+gx) (fy+gy) := by
  refine ⟨hF.1.add hG.1,hF.2.1.add hG.2.1,hF.2.2.1.add hG.2.2.1,?_⟩
  intro φ hφ hc hs
  have htest (v : Plane) (F G : Plane → ℂ) (hF' : LocallyIntegrableOn F U volume)
      (hG' : LocallyIntegrableOn G U volume)
      (h1 : (∫ p in U, f p * (fderiv ℝ φ p v:ℂ)) = -(∫ p in U, F p*(φ p:ℂ)))
      (h2 : (∫ p in U, g p * (fderiv ℝ φ p v:ℂ)) = -(∫ p in U, G p*(φ p:ℂ))) :
      (∫ p in U, (f+g) p * (fderiv ℝ φ p v:ℂ)) = -(∫ p in U, (F+G) p*(φ p:ℂ)) := by
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (compact_smooth_test_deriv_mul_integrableOn hU hF.1 φ hφ hc hs v)
        (compact_smooth_test_deriv_mul_integrableOn hU hG.1 φ hφ hc hs v),
      integral_add (compact_smooth_test_mul_integrableOn hU hF' φ hφ hc hs)
        (compact_smooth_test_mul_integrableOn hU hG' φ hφ hc hs),
      h1,h2,neg_add]
  exact ⟨htest (1,0) fx gx hF.2.1 hG.2.1 (hF.2.2.2 φ hφ hc hs).1 (hG.2.2.2 φ hφ hc hs).1,
    htest (0,1) fy gy hF.2.2.1 hG.2.2.1 (hF.2.2.2 φ hφ hc hs).2 (hG.2.2.2 φ hφ hc hs).2⟩

/-- Complex trial coefficients commute with both weak derivatives. -/
theorem weak_gradient_smul {U : Set Plane} {f gx gy : Plane → ℂ}
    (c : ℂ) (h : WeakGradientOn U f gx gy) : WeakGradientOn U (c • f) (c • gx) (c • gy) := by
  refine ⟨h.1.smul c,h.2.1.smul c,h.2.2.1.smul c,?_⟩
  intro φ hφ hc hs
  constructor
  · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
    rw [(h.2.2.2 φ hφ hc hs).1,mul_neg]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
    rw [(h.2.2.2 φ hφ hc hs).2,mul_neg]

/-- A constant addition does not alter either distributional cotangent. -/
theorem weak_gradient_const {U : Set Plane} (hU : IsOpen U) (c : ℂ) :
    WeakGradientOn U (fun _ => c) 0 0 := by
  have hD (p v : Plane) : fderiv ℝ (fun _ : Plane => c) p v = 0 := by simp
  change WeakGradientOn U (fun _ => c) (fun _ => 0) (fun _ => 0)
  simpa only [hD] using (weakGradientOn_of_C1 hU (fun _ => c) contDiffOn_const)

/-- Zero function on an open patch gives zero weak derivatives there,
by the actual fundamental lemma for compact tests. -/
theorem weak_gradient_zero_on_open {U V : Set Plane} (hV : IsOpen V) (hSub : V ⊆ U)
    {f gx gy : Plane → ℂ} (h : WeakGradientOn U f gx gy)
    (hZero : ∀ p ∈ V, f p = 0) : ∀ᵐ p ∂volume.restrict V, gx p = 0 ∧ gy p = 0 := by
  have hv := weakGradientOn_mono hSub h
  have hG : WeakGradientOn V f 0 0 := by
    refine ⟨hv.1,locallyIntegrableOn_zero,locallyIntegrableOn_zero,?_⟩
    intro φ hφ hc hs
    have hI (v : Plane) : (∫ p in V, f p*(fderiv ℝ φ p v:ℂ))=0 := by
      calc
        _ = ∫ _p in V, (0:ℂ) := by
          apply setIntegral_congr_fun hV.measurableSet
          intro p hp
          change f p*(fderiv ℝ φ p v:ℂ) = 0
          rw [hZero p hp,zero_mul]
        _ = _ := integral_zero _ _
    simpa only [testX,testY,Pi.zero_apply,zero_mul,integral_zero,neg_zero] using ⟨hI (1,0),hI (0,1)⟩

  obtain ⟨hx,hy⟩ := weakGradientOn_unique hV hv hG
  exact hx.and hy

end WP.V5.Stage1.FermiCollar
