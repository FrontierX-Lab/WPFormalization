import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant

noncomputable section
universe u v
namespace WP.V5.Stage1.ShortBoundary
open WP WP.External

theorem classical_boundary_volume_estimate_proved {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    1 ≤ wpVolume G g n L / cuspVolume G g n ∧
      wpVolume G g n L / cuspVolume G g n ≤ Real.exp ((∑ i, L i) / 2) := by
  have h := WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_proof P G g n hs L hL
  exact ⟨h.1,h.2.2⟩

end WP.V5.Stage1.ShortBoundary
