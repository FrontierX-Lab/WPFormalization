import Papers.WP.Proof.Spectral.Huang.Records.RecordBudgets
import Papers.WP.Proof.HigherOrder.InverseLimitCoefficients

/-! The actual shifted ratio and its inverse-genus limit coefficients. -/
noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Real Finset

/-- Actual shifted WP boundary ratio, using z zero lengths and ell physical
boundary lengths. The equality z+ell+delta=n+2H0 is imposed in the theorem. -/
def localShiftedRatio {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n H₀ z ℓ : ℕ) (x : Fin ℓ→ℝ) (g : ℕ) : ℝ :=
  wpVolume G (g-H₀) (z+ℓ) (carrierBoundaryLengths z x)/cuspVolume G g n

/-- Source-canonical local coefficients defined from the actual ratios alone.
Genus i+H0+3 omits only a finite inadmissible prefix. No expansion theorem or
chosen coefficient family appears in this definition. -/
def localShiftedCoefficient {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n H₀ δ z ℓ : ℕ) (x : Fin ℓ→ℝ) (j : ℕ) : ℝ :=
  WP.HigherOrder.inverseLimitCoefficient
    (fun i => (8*Real.pi^2)^δ*((i+H₀+3:ℕ):ℝ)^δ*
      localShiftedRatio G n H₀ z ℓ x (i+H₀+3))
    (fun i => ((i+H₀+3:ℕ):ℝ)) j

end WP.V5.Spectral.RetainedProof
