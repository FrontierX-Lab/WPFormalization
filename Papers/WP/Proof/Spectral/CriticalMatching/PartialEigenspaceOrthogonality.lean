import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMatching
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Domain membership is retained for the actual partially defined operator. -/
theorem partial_eigenspaces_orthogonal (A : H →ₗ.[ℂ] H)
    (hA : A.IsFormalAdjoint A) (lam mu : ℝ) (hne : lam ≠ mu) :
    Submodule.IsOrtho (eigenspace A lam) (eigenspace A mu) := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  intro u hu v hv
  obtain ⟨hu,hAu⟩ := (mem_eigenspace_iff A lam u).mp hu
  obtain ⟨hv,hAv⟩ := (mem_eigenspace_iff A mu v).mp hv
  have h := hA ⟨u,hu⟩ ⟨v,hv⟩
  rw [hAu,hAv] at h
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  have hz : ((lam : ℂ)-(mu : ℂ)) * inner ℂ u v = 0 := by
    rw [sub_mul,sub_eq_zero]
    exact h
  rcases mul_eq_zero.mp hz with he|he
  · exact False.elim (hne (Complex.ofReal_injective (sub_eq_zero.mp he)))
  · exact he

end WP.V5.Stage1.CriticalMatching
