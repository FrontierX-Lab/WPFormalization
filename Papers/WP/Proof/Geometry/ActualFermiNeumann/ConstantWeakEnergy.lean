import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.NeumannEnergyTarget
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Constants have zero literal distributional energy on the actual domain.
No boundary condition, Poincare inequality or Neumann spectral conclusion is
assumed. Compact tests stay inside the physical domain interior. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open ClassicalTargets

/-- The integral of the genuine directional derivative of a compact test is zero. -/
theorem compact_test_derivative_integral (phi : Plane → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcompact : HasCompactSupport phi) (v : Plane) :
    (∫ p, fderiv ℝ phi p v) = 0 := by
  have hdiff : Differentiable ℝ phi := hphi.differentiable (by simp)
  have hcont : Continuous (fun p => fderiv ℝ phi p v) :=
    (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : Integrable (fun p => fderiv ℝ phi p v) volume :=
    hcont.integrable_of_hasCompactSupport (hcompact.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Plane => (1 : ℝ)) (g := phi) (v := v)
    (by simp)
    (by simpa using hint)
    (by simpa using hphi.continuous.integrable_of_hasCompactSupport hcompact)
    (fun _ _ => differentiableAt_const _) (fun p _ => hdiff p)
  simpa using h

theorem compact_test_derivative_setIntegral (Omega : Set Plane)
    (phi : Plane → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcompact : HasCompactSupport phi) (hsupport : tsupport phi ⊆ Omega) (v : Plane) :
    (∫ p in Omega, (fderiv ℝ phi p v : ℂ)) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_complex_ofReal, compact_test_derivative_integral phi hphi hcompact v]
    simp
  · intro p hp
    have hout : p ∉ tsupport (fun q => fderiv ℝ phi q v) :=
      fun h => hp (hsupport (tsupport_fderiv_apply_subset ℝ v h))
    exact_mod_cast image_eq_zero_of_notMem_tsupport hout

/-- Every constant, with its zero derivatives, satisfies the full weak-test formula. -/
theorem weakGradientOn_const (Omega : Set Plane) (c : ℂ) :
    WeakGradientOn Omega (fun _ => c) (fun _ => 0) (fun _ => 0) := by
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const 0,
    locallyIntegrableOn_const 0, ?_⟩
  intro phi hphi hcompact hsupport
  constructor
  · simp only [testX, zero_mul, integral_zero, neg_zero]
    rw [integral_const_mul, compact_test_derivative_setIntegral Omega phi hphi
      hcompact hsupport (1, 0), mul_zero]
  · simp only [testY, zero_mul, integral_zero, neg_zero]
    rw [integral_const_mul, compact_test_derivative_setIntegral Omega phi hphi
      hcompact hsupport (0, 1), mul_zero]

/-- Weak derivatives depend only on the actual function on the test domain. -/
theorem weakGradientOn_congr {Omega : Set Plane} (hOmega : MeasurableSet Omega)
    {f f' gx gy : Plane → ℂ} (hf : WeakGradientOn Omega f gx gy)
    (heq : EqOn f f' Omega) : WeakGradientOn Omega f' gx gy := by
  obtain ⟨hlocal, hx, hy, htest⟩ := hf
  refine ⟨hlocal.congr (heq.aeEq_restrict hOmega), hx, hy, ?_⟩
  intro phi hphi hcompact hsupport
  obtain ⟨hx, hy⟩ := htest phi hphi hcompact hsupport
  constructor
  · rw [← hx]
    apply setIntegral_congr_fun hOmega
    intro p hp
    dsimp only
    rw [heq hp]
  · rw [← hy]
    apply setIntegral_congr_fun hOmega
    intro p hp
    dsimp only
    rw [heq hp]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (hI : (interior C).Nonempty)

theorem planeInterior_isOpen : IsOpen (planeInterior C) := by
  have heq : planeInterior C = Complex.equivRealProdCLM.symm ⁻¹'
      (((↑) : ℍ → ℂ) '' interior C) := by
    ext p
    constructor
    · rintro ⟨hp, hpc⟩
      exact ⟨⟨⟨p.1, p.2⟩, hp⟩, hpc, rfl⟩
    · rintro ⟨z, hz, hzp⟩
      change (z : ℂ) = ⟨p.1, p.2⟩ at hzp
      have heIm := congrArg Complex.im hzp
      change z.im = p.2 at heIm
      have hp : 0 < p.2 := heIm ▸ z.im_pos
      refine ⟨hp, ?_⟩
      have he : (⟨⟨p.1, p.2⟩, hp⟩ : ℍ) = z :=
        UpperHalfPlane.ext hzp.symm
      rwa [he]
  rw [heq]
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_interior).preimage
    Complex.equivRealProdCLM.symm.continuous

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem domain_constant_weak_gradient (c : ℂ) :
    WeakGradientOn (planeInterior C)
      (domainPlaneLift Γ C hI (fun _ => c)) (fun _ => 0) (fun _ => 0) := by
  have heq : ∀ p ∈ planeInterior C, domainPlaneLift Γ C hI (fun _ => c) p = c := by
    intro p hp
    obtain ⟨hp, _⟩ := hp
    simp [domainPlaneLift, hp]
  rcases weakGradientOn_const (planeInterior C) c with ⟨hf, hgx, hgy, htest⟩
  refine ⟨hf.congr (ae_restrict_of_forall_mem (planeInterior_isOpen C).measurableSet ?_),
    hgx, hgy, ?_⟩
  · intro p hp
    exact (heq p hp).symm
  · intro phi hphi hcompact hsupport
    obtain ⟨hx, hy⟩ := htest phi hphi hcompact hsupport
    constructor
    · rw [← hx]
      apply setIntegral_congr_fun
      · exact (planeInterior_isOpen C).measurableSet
      · intro p hp
        dsimp only
        rw [heq p hp]
    · rw [← hy]
      apply setIntegral_congr_fun
      · exact (planeInterior_isOpen C).measurableSet
      · intro p hp
        dsimp only
        rw [heq p hp]

theorem domainWeakEnergy_const (c : ℂ) :
    domainWeakEnergy Γ C hI (fun _ => c) = 0 := by
  apply le_antisymm
  · unfold domainWeakEnergy
    refine (iInf_le_of_le (fun _ => 0) (iInf_le_of_le (fun _ => 0)
      (iInf_le_of_le (domain_constant_weak_gradient Γ C hI c) ?_)))
    simp [domainGradientEnergy]
  · exact bot_le

/-- This uses an actual constant representative of the very same L2 space. -/
theorem neumannFormEnergy_const (c : ℂ)
    (hc : MemLp (fun _ : Space Γ C => c) 2 (canonicalArea Γ C)) :
    neumannFormEnergy Γ C hI (hc.toLp (fun _ => c)) = 0 := by
  apply le_antisymm
  · unfold neumannFormEnergy
    exact iInf_le_of_le (fun _ => c) (iInf_le_of_le hc (iInf_le_of_le rfl
      (le_of_eq (domainWeakEnergy_const Γ C hI c))))
  · exact bot_le

end WP.V5.Stage1.FermiCollar
