import Papers.WP.Proof.Statements.ZografConstant
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! Corollary 1.2 for the same measured cusp volumes as Theorem 1.1. -/

namespace WP

open AlgebraicGeometry.MarkedCurves.StableReal.Joint (measuredCusp)
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
  (jointGeometry jointTheory joint_identifier)

theorem actual_corollary_one_two (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      |measuredCusp g n /
        ((2*g+n-3).factorial*(4*Real.pi^2)^(2*g+n-3)/Real.sqrt (Real.pi*g))-1| ≤ C/g := by
  obtain ⟨C, hC, g₀, h⟩ := zograf_constant jointTheory n
  refine ⟨C, hC, max g₀ 2, fun g hg => ?_⟩
  have hs : Stable g n := by unfold Stable; omega
  rw [← joint_identifier.2.2.2.2.2.1,
    Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n hs]
  exact h g ((le_max_left _ _).trans hg)

end WP
