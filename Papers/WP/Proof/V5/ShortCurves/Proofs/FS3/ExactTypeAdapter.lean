import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.Complete
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

noncomputable section
namespace WP.V5.Stage1.ShortFS3
open Set Task2.ShortCurves

theorem separating_volume_sum_full_exactTypeAdapter (P : WP.PsiTheory) :
    (∀ g n : ℕ, 2 ≤ g →
      WP.RandomGeometry.primitiveSeparatingVolumeSum P g n =
        (2 * Real.pi ^ 2)⁻¹ *
          (WP.realCoeff (WP.RandomGeometry.primitiveSeparatingSeries P g) n /
            WP.realCoeff (WP.Phi P g) n)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ G₀ : ℕ,
      ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
        WP.RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C₂ / g ∧
        (2 ≤ n →
          let x := WP.RandomGeometry.primitiveSaddleX g n
          let Y := WP.inverseY x
          let B := (n : ℝ) * WP.a Y * WP.r Y ^ 2 / (x * (g : ℝ) ^ 2)
          WP.RandomGeometry.primitiveSeparatingVolumeSum P g n =
            ((n : ℝ) / ((2 * Real.pi ^ 2) * x)) *
              ((WP.RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re /
                WP.markedF P g 1 x) *
              (tiltedCoefficientMass (WP.RandomGeometry.primitiveSeparatingSeries P g) n x /
                tiltedCoefficientMass (iteratedDeriv 1 (WP.Phi P g)) (n - 1) x) ∧
          WP.RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C₁ * B ∧
          C₁ * B ≤ C₂ / g)) := by
  exact separating_volume_sum_full_proved P

end WP.V5.Stage1.ShortFS3
