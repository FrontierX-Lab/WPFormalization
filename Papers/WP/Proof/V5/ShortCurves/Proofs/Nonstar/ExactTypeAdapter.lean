import Papers.WP.Proof.V5.ShortCurves.Proofs.Nonstar.ActualExpectation
import Papers.WP.Proof.V5.ShortCurves.AuxiliaryDefinitions

noncomputable section
universe u v w z
namespace WP.V5.Stage1.ShortNonstar
open Set Filter MeasureTheory WP.External
open scoped Topology

theorem nonstar_cut_explicit_rate_exactTypeAdapter
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (r : ℕ) (k : Fin r → ℕ) (hk : ∀ i, 2 ≤ k i)
    (lo hi : Fin r → ℝ) (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i ≤ hi i) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ → ℕ,
      Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop →
      ∀ᶠ g : ℕ in atTop, ∀ hg : 2 ≤ g,
        ∀ o : WP.RandomGeometry.GeneralPlanarRemainderOrbit T g (n g) r k,
          let a := WP.RandomGeometry.generalPlanarOrbitCusps T (by omega : 1 ≤ g) o.val
          let d := WP.RandomGeometry.generalPlanarOrbitDegree T (by omega : 1 ≤ g) o.val
          let x := WP.RandomGeometry.primitiveSaddleX g (n g)
          let B := (n g : ℝ) ^ ((d : ℤ) - (r : ℤ)) * x ^ (a - d - r)
          WP.RandomGeometry.generalPlanarRemainderMomentTerm T o
            (WP.RandomGeometry.generalPlanarStarScaledWindows r
              (WP.RandomGeometry.primitivePlanarEffectiveScale g (n g)) lo hi) ≤ C₁ * B ∧
          C₁ * B ≤ C₂ / (n g : ℝ) := by
  exact nonstar_cut_explicit_rate_proved T MI r k hk lo hi hlo hhi

end WP.V5.Stage1.ShortNonstar
