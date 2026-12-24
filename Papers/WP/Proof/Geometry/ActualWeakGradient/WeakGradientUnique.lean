import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets
import Mathlib.Analysis.Distribution.Distribution

/-! Uniqueness of the literal weak derivatives used by the actual form.
This consumes Mathlib's proved fundamental lemma for compact smooth tests;
it introduces no classical admission or desired gradient-energy identity. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem whole_test_eq_restricted (Omega : Set Plane)
    (phi : Plane → ℝ) (hsupport : tsupport phi ⊆ Omega) (g : Plane → ℂ) :
    (∫ p, phi p • g p) = ∫ p in Omega, g p * (phi p : ℂ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by simp [Complex.real_smul, mul_comm]
  · intro p hp
    have hphi : phi p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp (hsupport h))
    simp [hphi]

theorem compact_test_pairing_unique {Omega : Set Plane} (hOmega : IsOpen Omega)
    (g g' : Plane → ℂ) (hg : LocallyIntegrableOn g Omega volume)
    (hg' : LocallyIntegrableOn g' Omega volume)
    (heq : ∀ phi : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ p in Omega, g p * (phi p : ℂ)) = ∫ p in Omega, g' p * (phi p : ℂ)) :
    g =ᵐ[volume.restrict Omega] g' := by
  have hzero : ∀ᵐ p ∂volume, p ∈ Omega → (g - g') p = 0 := by
    apply hOmega.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.sub hg')
    intro phi hphi hcompact hsupport
    let test : TestFunction ⟨Omega, hOmega⟩ ℝ ⊤ := ⟨phi, hphi, hcompact, hsupport⟩
    have hi : Integrable (fun p => phi p • g p) volume := test.integrable_smul hg
    have hi' : Integrable (fun p => phi p • g' p) volume := test.integrable_smul hg'
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi hi', whole_test_eq_restricted Omega phi hsupport g,
      whole_test_eq_restricted Omega phi hsupport g', heq phi hphi hcompact hsupport, sub_self]
  filter_upwards [(ae_restrict_iff' hOmega.measurableSet).mpr hzero] with p hp
  exact sub_eq_zero.mp hp

/-- Both coordinate derivatives are genuinely unique on the original open
test domain, with the original full weak formulas and complex functions. -/
theorem weakGradientOn_unique {Omega : Set Plane} (hOmega : IsOpen Omega)
    {f gx gy gx' gy' : Plane → ℂ}
    (h : WeakGradientOn Omega f gx gy) (h' : WeakGradientOn Omega f gx' gy') :
    gx =ᵐ[volume.restrict Omega] gx' ∧ gy =ᵐ[volume.restrict Omega] gy' := by
  constructor
  · apply compact_test_pairing_unique hOmega gx gx' h.2.1 h'.2.1
    intro phi hphi hcompact hsupport
    exact neg_injective ((h.2.2.2 phi hphi hcompact hsupport).1.symm.trans
      (h'.2.2.2 phi hphi hcompact hsupport).1)
  · apply compact_test_pairing_unique hOmega gy gy' h.2.2.1 h'.2.2.1
    intro phi hphi hcompact hsupport
    exact neg_injective ((h.2.2.2 phi hphi hcompact hsupport).2.symm.trans
      (h'.2.2.2 phi hphi hcompact hsupport).2)

end WP.V5.Stage1.FermiCollar
