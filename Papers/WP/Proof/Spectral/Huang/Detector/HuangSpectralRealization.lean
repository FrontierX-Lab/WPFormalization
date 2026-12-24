import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry
import Papers.WP.Proof.External.SpectralGeometry
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Finsupp.Basic

/-! Classical SAME-surface identification of the old positive-eigenvalue
sequence. It is not inferred from the Option ordering interface and contains
no probabilistic law, critical bound or comparison with a pants process. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External WP.External.HyperbolicPacking MeasureTheory Set Real

def hyperbolicEigenfunctionLift (F : QuotientSurface.{u}) (φ : F.Point → ℂ)
    (z : ℝ × ℝ) : ℂ :=
  if h : 0 < z.2 then φ (F.project ⟨⟨z.1, z.2⟩, h⟩) else 0

/-- The positive hyperbolic Laplacian is −y²(∂xx+∂yy), with the actual
quotient projection and its actual hyperbolic area. Smooth L² eigenfunctions
include both cuspidal and residual eigenfunctions. -/
def HyperbolicL2Eigenfunction (F : QuotientSurface.{u}) (φ : F.Point → ℂ) (ℓ : ℝ) : Prop :=
  MemLp φ 2 F.area ∧
  ContDiffOn ℝ 2 (hyperbolicEigenfunctionLift F φ) {z : ℝ × ℝ | 0 < z.2} ∧
  ∀ x y : ℝ, 0 < y →
    -(y : ℂ) ^ 2 *
      (iteratedDeriv 2 (fun t : ℝ => hyperbolicEigenfunctionLift F φ (t, y)) x +
       iteratedDeriv 2 (fun t : ℝ => hyperbolicEigenfunctionLift F φ (x, t)) y) =
      (ℓ : ℂ) * hyperbolicEigenfunctionLift F φ (x, y)

/-- Ordinary classical spectral realization, not a completed instance.
Completeness identifies all L² eigenvalues below 1/4 and their multiplicities;
it does not classify them as cuspidal, so residual eigenvalues are retained.
The context fixes the actual surface already used in the WP orbital formula.
Source: standard spectral theory of complete finite-area hyperbolic surfaces,
in Huang v1 §§1,5 (the subsequent raw trace inputs use this same realization). -/
structure HuangSpectralRealization {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H) (S : SpectralGeometry H) where
  eigenfunction : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
    ℕ → (A.ambient.model g n X).surface.Point → ℂ
  equation : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ℓ : ℝ),
    S.positiveEigenvalue X j = some ℓ →
      HyperbolicL2Eigenfunction (A.ambient.model g n X).surface (eigenfunction g n X j) ℓ
  orthonormal : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (i j : ℕ) (ℓ μ : ℝ),
    S.positiveEigenvalue X i = some ℓ → S.positiveEigenvalue X j = some μ →
      (∫ p, star (eigenfunction g n X i p) * eigenfunction g n X j p
        ∂(A.ambient.model g n X).surface.area) = if i = j then 1 else 0
  constant_orthogonal : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ℓ : ℝ),
    S.positiveEigenvalue X j = some ℓ →
      (∫ p, eigenfunction g n X j p ∂(A.ambient.model g n X).surface.area) = 0
  finite_below : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (t : ℝ), t < 1 / 4 →
    {j : ℕ | ∃ ℓ : ℝ, S.positiveEigenvalue X j = some ℓ ∧ ℓ ≤ t}.Finite
  eigenspace_complete : ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0))
    (ℓ : ℝ) (φ : (A.ambient.model g n X).surface.Point → ℂ), 0 < ℓ → ℓ < 1 / 4 →
    HyperbolicL2Eigenfunction (A.ambient.model g n X).surface φ ℓ →
      ∃ c : ℕ →₀ ℂ, (∀ j ∈ c.support, S.positiveEigenvalue X j = some ℓ) ∧
        φ =ᵐ[(A.ambient.model g n X).surface.area]
          fun p => ∑ j ∈ c.support, c j * eigenfunction g n X j p

def huangPositiveCount {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) : ℕ :=
  Nat.card {j : ℕ | ∃ ℓ : ℝ, S.positiveEigenvalue X j = some ℓ ∧ ℓ ≤ t}

def huangExpectedPositiveCount {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H)
    (g n : ℕ) (t : ℝ) : ℝ := ∫ X, (huangPositiveCount S X t : ℝ) ∂wpProbability G g n

lemma huangPositiveCount_nonpositive {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) {t : ℝ} (ht : t ≤ 0) : huangPositiveCount S X t = 0 := by
  have he : {j : ℕ | ∃ ℓ : ℝ, S.positiveEigenvalue X j = some ℓ ∧ ℓ ≤ t} = ∅ := by
    ext j
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨ℓ, hℓ, hℓt⟩
    have hh := S.positive X j ℓ hℓ
    linarith
  simp [huangPositiveCount, he]

end WP.V5.Spectral
