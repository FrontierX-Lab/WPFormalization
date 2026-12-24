import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbitalExpansionDefinitions

import Papers.WP.Proof.Spectral.Huang.SplitAdditiveExpansion
import Papers.WP.Proof.Spectral.Huang.WeakLongFibre

/-! Huang Theorem 4.8 on its additive genus domain. Split at unit length,
then estimate the long carrier against the original edge measure. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External Real Finset

def OriginalOrbitalExpansion {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (κ : HuangCoefficients) (C : ℕ) : Prop :=
  ∀ (g n R : ℕ) (f : ℝ → ℝ) (T B : ℝ), 3 ≤ g → HuangTest f T B →
    ((C:ℝ)*(n+1:ℝ)^2+((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g) →
    huangOrbitalRemainder G H κ g n R f T ≤
      ((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)/(g:ℝ)^(R+1)*
        (n+1:ℝ)^(R+2)*exp (3*T)*B

/-- Published original-scope orbital expansion only. Neither the new critical
range, the unabsorbed all-E aggregate, nor polynomial/count transfer is a field. -/
theorem original_orbital_expansion_exists {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) :
    ∃ κ : HuangCoefficients, ∃ C : ℕ, 8 ≤ C ∧ OriginalOrbitalExpansion G H κ C := by
  exact ⟨actualLimitCoefficients G H, RecordsProof.split_additive_expansion G H A
    (RecordsProof.long_weighted_fibre_integrable A)⟩

def originalCoefficients {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) : HuangCoefficients :=
  Classical.choose (original_orbital_expansion_exists G H A)

def originalExpansionConstant {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) : ℕ :=
  Classical.choose (Classical.choose_spec (original_orbital_expansion_exists G H A))

lemma originalExpansionConstant_spec {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) :
    8 ≤ originalExpansionConstant G H A ∧
      OriginalOrbitalExpansion G H (originalCoefficients G H A) (originalExpansionConstant G H A) :=
  Classical.choose_spec (Classical.choose_spec (original_orbital_expansion_exists G H A))

end WP.V5.Spectral.CriticalCountProof
