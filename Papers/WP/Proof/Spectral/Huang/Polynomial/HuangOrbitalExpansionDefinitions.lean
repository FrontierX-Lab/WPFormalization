import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real Finset

abbrev HuangCoefficients := ℕ → ℕ → (ℝ → ℝ) → ℝ

def huangOrder (R : ℕ) (T : ℝ) : ℕ := R + ⌈T⌉₊ + 1

def huangOrbitalRemainder {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (κ : HuangCoefficients)
    (g n R : ℕ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  |huangOrbitalExpectation G H g n f T - huangLeadingOrbital f -
    ∑ j ∈ Finset.Icc 1 R, κ j n f / (g : ℝ) ^ j|


end WP.V5.Spectral
