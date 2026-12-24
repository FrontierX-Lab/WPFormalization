import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolumeTarget
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.ActualSharpNumericalProfiles

/-! The independently stated Huang arXiv:2611.01477v1 Lemma4.2, pp30–31,
equations4.3–4.4. The complete statement and proof have been read locally.
Its threshold is genuinely linear in n+1, independent of boundary length.
No retained sum, positive-tail estimate, unabsorbed orbital theorem or
statistical conclusion is included in this classical input. -/
noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Real Finset

/-- Exact independent local Lemma4.2 scope. The normalization and coefficient
family are actual inverse-genus limits. Its classical proof identifies these
with the unique canonical Q_j; no aggregate record or orbital error is assumed. -/
theorem local_shifted_volume_classical {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ c : ℕ,2 ≤ c ∧ ∀(J H₀ δ n z ℓ : ℕ)(x : Fin ℓ→ℝ),
      1 ≤ δ → 1 ≤ z+ℓ → z+ℓ+δ=n+2*H₀ → (∀i,0 ≤ x i) →
      let L := J+H₀+δ+1
      (∀g:ℕ,(((c*L:ℕ):ℝ)^c*(n+1:ℝ) ≤ g) →
        |localShiftedRatio G n H₀ z ℓ x g-
          ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*
            (∑j∈range (J+1),localShiftedCoefficient G n H₀ δ z ℓ x j/(g:ℝ)^j)| ≤
          (1/(g:ℝ)^(δ+J+1))*(n+1:ℝ)^(J+1)*
            (((c*L:ℕ):ℝ)^(c*(J+1)))*(1+∑i,x i)^(2*J+2)*exp ((∑i,x i)/2)) ∧
      ∀j:ℕ,j ≤ J →
        |localShiftedCoefficient G n H₀ δ z ℓ x j| ≤
          (n+1:ℝ)^j*(((c*L:ℕ):ℝ)^(c*j))*(1+∑i,x i)^(2*j)*exp ((∑i,x i)/2) := by
  exact LeadingPantsVolumeProof.local_shifted_volume_classical_of_boundary_expansion G
    (LeadingPantsVolumeProof.physical_boundary_expansion_of_sharp_profiles G
      (LeadingPantsVolumeProof.actual_sharp_numerical_profile_expansion P))

end WP.V5.Spectral.RetainedProof
