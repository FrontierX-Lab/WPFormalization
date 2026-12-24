import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! A C1 function on the actual open test domain supplies its genuine weak
gradient. Local compact-test integrability and integration by parts are proved
using existing Mathlib theorems; no weak-energy identity is assumed. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem scalar_test_to_set (Omega : Set Plane) (phi : Plane → ℝ)
    (hsupport : tsupport phi ⊆ Omega) (g : Plane → ℂ) :
    (∫ p, phi p • g p) = ∫ p in Omega, g p * (phi p : ℂ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by simp [Complex.real_smul, mul_comm]
  · intro p hp
    have hz : phi p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hsupport h))
    simp [hz]

theorem open_C1_directional_weak_formula {Omega : Set Plane} (hOmega : IsOpen Omega)
    (f : Plane → ℂ) (hf : ContDiffOn ℝ 1 f Omega)
    (phi : Plane → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hcompact : HasCompactSupport phi) (hsupport : tsupport phi ⊆ Omega) (v : Plane) :
    (∫ p in Omega, f p * (fderiv ℝ phi p v : ℂ)) =
      -(∫ p in Omega, fderiv ℝ f p v * (phi p : ℂ)) := by
  let test : TestFunction ⟨Omega, hOmega⟩ ℝ ⊤ := ⟨phi, hphi, hcompact, hsupport⟩
  have hdphi : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ phi p v) :=
    (hphi.fderiv_right (by simp)).clm_apply contDiff_const
  have hsderiv : tsupport (fun p => fderiv ℝ phi p v) ⊆ Omega :=
    (tsupport_fderiv_apply_subset ℝ v).trans hsupport
  let dtest : TestFunction ⟨Omega, hOmega⟩ ℝ ⊤ :=
    ⟨fun p => fderiv ℝ phi p v, hdphi, hcompact.fderiv_apply ℝ v, hsderiv⟩
  have hlocal : LocallyIntegrableOn f Omega volume :=
    hf.continuousOn.locallyIntegrableOn hOmega.measurableSet
  have hdlocal : LocallyIntegrableOn (fun p => fderiv ℝ f p v) Omega volume :=
    ((hf.continuousOn_fderiv_of_isOpen hOmega le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn hOmega.measurableSet
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := phi) (g := f) (v := v)
    (dtest.integrable_smul hlocal) (test.integrable_smul hdlocal)
    (test.integrable_smul hlocal)
    (fun p _ => (hphi.differentiable (by simp)) p)
    (fun p hp => (hf.differentiableOn (by norm_num)).differentiableAt
      (hOmega.mem_nhds (hsupport hp)))
  rw [scalar_test_to_set Omega phi hsupport,
    scalar_test_to_set Omega (fun p => fderiv ℝ phi p v) hsderiv] at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

/-- The actual full weak formula, with both original coordinate directions. -/
theorem weakGradientOn_of_C1 {Omega : Set Plane} (hOmega : IsOpen Omega)
    (f : Plane → ℂ) (hf : ContDiffOn ℝ 1 f Omega) :
    WeakGradientOn Omega f (fun p => fderiv ℝ f p (1, 0))
      (fun p => fderiv ℝ f p (0, 1)) := by
  have hd (v : Plane) : LocallyIntegrableOn (fun p => fderiv ℝ f p v) Omega volume :=
    ((hf.continuousOn_fderiv_of_isOpen hOmega le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn hOmega.measurableSet
  refine ⟨hf.continuousOn.locallyIntegrableOn hOmega.measurableSet, hd (1, 0), hd (0, 1), ?_⟩
  intro phi hphi hcompact hsupport
  exact ⟨open_C1_directional_weak_formula hOmega f hf phi hphi hcompact hsupport (1, 0),
    open_C1_directional_weak_formula hOmega f hf phi hphi hcompact hsupport (0, 1)⟩

end WP.V5.Stage1.FermiCollar
