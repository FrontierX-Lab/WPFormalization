import Papers.WP.Proof.Statements.AbsoluteVolume
import Papers.WP.Proof.Statements.UnmarkedReduction
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! The sharp uniform leading term and exact unmarked reduction for the measured WP volumes. -/

namespace WP

open Filter
open AlgebraicGeometry.MarkedCurves.StableReal.Joint (measuredCusp)
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
  (jointGeometry jointTheory joint_identifier)

private theorem measured_volume_for_large_genus (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    measuredCusp g n = volumeModel jointTheory g n := by
  have hs : Stable g n := by unfold Stable; omega
  rw [← joint_identifier.2.2.2.2.2.1]
  exact Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n hs

/-- Equation (11.6) uses the one-marked measured volume and the original cusp correction. -/
theorem actual_unmarked_reduction (g : ℕ) (hg : 2 ≤ g) :
    measuredCusp g 0 =
      measuredCusp g 1 * cuspCorrection jointTheory g 0 0 / (4 * Real.pi^2 * (2*(g : ℝ)-2)) ∧
    leadingVolume g 1 / (4 * Real.pi^2 * (2*(g : ℝ)-2) * leadingVolume g 0) =
      Real.sqrt (1+1/(2*(g : ℝ)-1)) := by
  rw [measured_volume_for_large_genus g hg 0, measured_volume_for_large_genus g hg 1]
  exact unmarked_reduction jointTheory g hg

/-- Both bounds of Theorem 11.1 on the same measured family, including zero cusps. -/
theorem actual_absolute_volume :
    (∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      (⨆ n : ℕ, |measuredCusp g n / leadingVolume g n - 1|) ≤ C / g) ∧
    (7/12 - 17/(6*Real.pi^2) ≤ liminf
      (fun g : ℕ => (g : ℝ) * ⨆ n : ℕ, |measuredCusp g n / leadingVolume g n - 1|) atTop) ∧
    0 < 7/12 - 17/(6*Real.pi^2) := by
  obtain ⟨⟨C, hC, g₀, hu⟩, hl, hp⟩ := absolute_volume jointTheory
  refine ⟨⟨C, hC, max g₀ 2, fun g hg => ?_⟩, ?_, hp⟩
  · apply ciSup_le
    intro n
    rw [measured_volume_for_large_genus g ((le_max_right _ _).trans hg) n]
    exact hu g ((le_max_left _ _).trans hg) n
  · have hev :
        (fun g : ℕ => (g : ℝ) * ⨆ n : ℕ, |measuredCusp g n / leadingVolume g n - 1|) =ᶠ[atTop]
        (fun g : ℕ => (g : ℝ) * ⨆ n : ℕ,
          |volumeModel jointTheory g n / leadingVolume g n - 1|) := by
      filter_upwards [eventually_ge_atTop 2] with g hg
      simp only [measured_volume_for_large_genus g hg]
    rw [liminf_congr hev]
    exact hl

end WP
