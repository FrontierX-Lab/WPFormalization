import Papers.WP.Proof.Volumes.FixedGenusBoundaryUniform
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeDefinitions

/-! Fixed-genus WP boundary ratios on every finite physical-length box.
The original generating coefficients are compared through their critical amplitudes. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.Geometry.Classical
open WP.External WP.Task2.CoefficientsWindows Set

theorem fixed_genus_bounded_boundary :
  ∀ (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ),
    ∀ (L₀ : ℝ), 0 ≤ L₀ → ∀ (ε : ℝ), 0 < ε →
      ∃ N : ℕ, 3 ≤ N ∧ ∀ j : ℕ, N ≤ j →
        ∀ L : Fin p → ℝ, (∀ i, L i ∈ Icc 0 L₀) →
          |wpVolume G g (p+j) (extendBoundaryLengths (p+j) L) / cuspVolume G g (p+j) -
            ∏ i, WP.boundaryFactor WP.y₀ (L i)| ≤ ε := by
  intro P G g p L₀ hL₀ ε hε
  exact WP.FixedGenus.fixed_genus_geometric_boundary_uniform P G g p L₀ hL₀ ε hε

end WP.Geometry.Classical
