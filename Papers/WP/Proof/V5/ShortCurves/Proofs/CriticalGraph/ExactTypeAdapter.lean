import Papers.WP.Proof.V5.ShortCurves.Proofs.CriticalGraph.Complete
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
universe u v w z
namespace WP.V5.Stage1.CriticalGraph
open WP WP.External WP.V5.Task2.ShortCurves MeasureTheory
open scoped ENNReal

theorem critical_graph_envelope_exactTypeAdapter {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (k Q u₀ v₀ w₀ : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hw : 1 ≤ w₀)
    (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ,
      (n : ℝ) ≤ A * Real.sqrt g → ∀ S : WP.Critical.CutSkeleton k Q,
      S.Connected →
      let h : ℝ := 2 * (g : ℝ) - 2 + n
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * h ^ ((u₀ : ℝ) - w₀ + 1) *
          unstableDiskCuspSeries (n / h) ^ u₀ * unstableAnnulusCuspSeries (n / h) ^ v₀) ∧
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * (g : ℝ) ^ (1 - (w₀ : ℝ) - (v₀ : ℝ) / 2)) ∧
      (∫⁻ X, WP.Critical.CutGraphOrbits.cutMarkedPartitionCount T S
          (g:=g) (n:=n) u₀ v₀ w₀ L X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C * (g : ℝ) ^ (1 - (w₀ : ℝ) - ((v₀ : ℝ) + 1) / 2)) := by
  exact critical_graph_envelope_proved G T MI k Q u₀ v₀ w₀ hk hQ hw A L hA hL

end WP.V5.Stage1.CriticalGraph
