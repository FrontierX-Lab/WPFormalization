import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.Complete
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
universe u v w z
namespace WP.V5.Stage1.FixedPants
open MeasureTheory Filter Set WP.External
open scoped Topology

theorem fixed_pants_concentration_exactTypeAdapter
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (L : ℝ) (hL : 0 < L) (hcollar : L < 2 * Real.arsinh 1) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
        {X | η ≤ |(H.pantsCount X L : ℝ) /
          (WP.pantsScale g (n g) *
            Task2.ShortCurves.pantsBoundaryMass (WP.densityY ((n g : ℝ) / g)) L) - 1|})
        atTop (𝓝 0) := by
  exact fixed_pants_concentration_proved P G H T C MI n hn L hL hcollar


theorem pants_concentration_complete_exactTypeAdapter
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (S : SpectralGeometry H) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    (∀ (L : ℕ → ℝ), (∀ᶠ g in atTop, 0 < L g) →
      Tendsto L atTop (𝓝 0) →
      Tendsto (fun g : ℕ => WP.pantsScale g (n g) * L g ^ 2) atTop atTop →
      (∀ η : ℝ, 0 < η →
        Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
          {X | η ≤ |(H.pantsCount X (L g) : ℝ) /
            (WP.pantsScale g (n g) * L g ^ 2) - 1|}) atTop (𝓝 0)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
          {X | ∃ ℓ, S.positiveEigenvalue X
            (Nat.floor ((1 - ε) * (WP.pantsScale g (n g) * L g ^ 2)) - 1) = some ℓ ∧
            ℓ ≤ 6 * L g}) atTop (𝓝 1))) ∧
    (∀ L : ℝ, 0 < L → L < 2 * Real.arsinh 1 →
      ∀ η : ℝ, 0 < η →
        Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
          {X | η ≤ |(H.pantsCount X L : ℝ) /
            (WP.pantsScale g (n g) *
              Task2.ShortCurves.pantsBoundaryMass (WP.densityY ((n g : ℝ) / g)) L) - 1|})
          atTop (𝓝 0)) := by
  exact pants_concentration_complete_proved P G H T C MI S n hn

end WP.V5.Stage1.FixedPants
