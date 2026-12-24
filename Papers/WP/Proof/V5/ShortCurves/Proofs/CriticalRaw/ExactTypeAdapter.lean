import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalRaw.Complete
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
universe u v w z
namespace WP.V5.Stage1.CriticalRaw
open WP WP.External MeasureTheory
open scoped Classical ENNReal

theorem critical_cut_raw_majorant_exactTypeAdapter {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (k Q : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
      (n : ℝ) ≤ A * Real.sqrt g → ∀ S : WP.Critical.CutSkeleton k Q,
      ∀ s : Finset (WP.Critical.CutGraphOrbits.Orbits T S (g:=g) (n:=n)),
      ∀ B : WP.Critical.CutGraphOrbits.BoundedAllocation g n Q → Prop,
      (∀ o ∈ s, B (WP.Critical.CutGraphOrbits.boundedAllocation T S o)) →
      (∑ o ∈ s, ∫⁻ X, T.orbitSum o.val (WP.Critical.cutLengthTest k L) X
          ∂wpProbability G g n) ≤
        ENNReal.ofReal (C *
          (∑ a ∈ (WP.Critical.CutGraphOrbits.canonicalAllocations S g n).filter B,
            WP.Critical.CutGraphOrbits.allocationGamma S a) /
          Real.Gamma (WP.complexity g n)) := by
  exact critical_cut_raw_majorant_proved G T MI k Q hk hQ A L hA hL

end WP.V5.Stage1.CriticalRaw
