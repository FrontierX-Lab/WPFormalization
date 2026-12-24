import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant

noncomputable section
universe u v
namespace WP.V5.DenseGeometry
open Set Filter

theorem htsphere_boundary_volume_proved (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) (N : ℕ) (hN : 3 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ i, 0 ≤ L i) :
    External.cuspVolume G 0 N ≤ External.wpVolume G 0 N L ∧
    External.wpVolume G 0 N L ≤ External.cuspVolume G 0 N *
      ∏ i, (if L i = 0 then 1 else Real.sinh (L i / 2) / (L i / 2)) := by
  have hs : Stable 0 N := by unfold Stable; omega
  have hv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 N hs (by omega)
  have hb := WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_nonempty
    P G 0 N hs (by omega) L hL
  constructor
  · simpa only [one_mul] using (le_div_iff₀ hv).mp hb.1
  · simpa only [mul_comm] using (div_le_iff₀ hv).mp hb.2.1

end WP.V5.DenseGeometry
