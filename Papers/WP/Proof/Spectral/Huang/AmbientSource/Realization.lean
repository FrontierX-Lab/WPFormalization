import Papers.WP.Proof.Spectral.Huang.Detector.HuangSpectralRealization

/-! A normal same-Ambient spectral realization. No orbital integral,
WP expectation, carrier formula, or paper estimate is a field. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral MeasureTheory

structure AmbientSpectralRealization {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (S : SpectralGeometry H) where
  eigenfunction : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
    ℕ → (A.model g n X).surface.Point → ℂ
  equation : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ℓ : ℝ),
    S.positiveEigenvalue X j = some ℓ →
      HyperbolicL2Eigenfunction (A.model g n X).surface (eigenfunction g n X j) ℓ
  orthonormal : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (i j : ℕ) (ℓ μ : ℝ),
    S.positiveEigenvalue X i = some ℓ → S.positiveEigenvalue X j = some μ →
      (∫ p, star (eigenfunction g n X i p) * eigenfunction g n X j p
        ∂(A.model g n X).surface.area) = if i = j then 1 else 0
  constant_orthogonal : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ℓ : ℝ),
    S.positiveEigenvalue X j = some ℓ →
      (∫ p, eigenfunction g n X j p ∂(A.model g n X).surface.area) = 0
  finite_below : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (t : ℝ), t < 1 / 4 →
    {j : ℕ | ∃ ℓ : ℝ, S.positiveEigenvalue X j = some ℓ ∧ ℓ ≤ t}.Finite
  eigenspace_complete : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0))
    (ℓ : ℝ) (φ : (A.model g n X).surface.Point → ℂ), 0 < ℓ → ℓ < 1 / 4 →
    HyperbolicL2Eigenfunction (A.model g n X).surface φ ℓ →
      ∃ c : ℕ →₀ ℂ, (∀ j ∈ c.support, S.positiveEigenvalue X j = some ℓ) ∧
        φ =ᵐ[(A.model g n X).surface.area]
          fun p => ∑ j ∈ c.support, c j * eigenfunction g n X j p

namespace AmbientSpectralRealization
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
 {H : HyperbolicCurveGeometry.{u,v,w} G} {S : SpectralGeometry H}

def ofLegacy {A : HuangCarrierGeometry G H} (R : HuangSpectralRealization G H A S) :
    AmbientSpectralRealization A.ambient S where
  eigenfunction := R.eigenfunction
  equation := R.equation
  orthonormal := R.orthonormal
  constant_orthogonal := R.constant_orthogonal
  finite_below := R.finite_below
  eigenspace_complete := R.eigenspace_complete

def toLegacy {A : HuangCarrierGeometry G H} (R : AmbientSpectralRealization A.ambient S) :
    HuangSpectralRealization G H A S where
  eigenfunction := R.eigenfunction
  equation := R.equation
  orthonormal := R.orthonormal
  constant_orthogonal := R.constant_orthogonal
  finite_below := R.finite_below
  eigenspace_complete := R.eigenspace_complete

theorem toLegacy_ofLegacy {A : HuangCarrierGeometry G H} (R : HuangSpectralRealization G H A S) :
    toLegacy (ofLegacy R) = R := rfl

theorem ofLegacy_toLegacy {A : HuangCarrierGeometry G H} (R : AmbientSpectralRealization A.ambient S) :
    ofLegacy (toLegacy R) = R := rfl

end AmbientSpectralRealization
end WP.V5.AmbientSpectral
