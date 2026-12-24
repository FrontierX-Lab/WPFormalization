import Papers.WP.Proof.V5.ShortCurves.Proofs.BoundaryEstimate.Complete
import Papers.WP.Proof.V5.ShortCurves.Definitions

noncomputable section
universe u v
namespace WP.V5.Stage1.ShortBoundary
open WP WP.External

theorem classical_boundary_volume_estimate_exactTypeAdapter {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    1 ≤ wpVolume G g n L / cuspVolume G g n ∧
      wpVolume G g n L / cuspVolume G g n ≤ Real.exp ((∑ i, L i) / 2) := by
  exact classical_boundary_volume_estimate_proved G g n hs L hL

end WP.V5.Stage1.ShortBoundary
