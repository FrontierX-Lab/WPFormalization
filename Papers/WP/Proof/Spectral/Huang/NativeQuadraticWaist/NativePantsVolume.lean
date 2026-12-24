import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarVolume
import Papers.WP.Proof.Geometry.Bridge

noncomputable section
universe u v
namespace WP.V5.Spectral.NativeQuadraticWaistProof
open WP WP.External

/-- Actual intrinsic orbifold V0,3 is exactly1 at every nonnegative physical
boundary vector. The existing finite P.base0 computation is reused. -/
theorem actual_pants_volume {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (L:Fin 3→ℝ)(hL:∀i,0 ≤ L i) : wpVolume G 0 3 L=1 := by
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G 0 3 L (by decide) hL]
  exact WP.RandomGeometry.pants_boundary_volume_genus_zero_three P L

end WP.V5.Spectral.NativeQuadraticWaistProof
