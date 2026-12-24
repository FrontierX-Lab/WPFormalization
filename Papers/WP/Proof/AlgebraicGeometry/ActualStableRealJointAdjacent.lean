import Papers.WP.Proof.Statements.AdjacentEndpointLimits
import Papers.WP.Proof.Statements.AdjacentLimit
import Papers.WP.Proof.Statements.QuantitativeAdjacent
import Papers.WP.Proof.Statements.MixedLogConcavity
import Papers.WP.Proof.Statements.BracketDifferences
import Papers.WP.Proof.Statements.TopAnchor
import Papers.WP.Proof.Statements.BottomLogBound
import Papers.WP.Proof.Coefficients.AdjacentDiscreteSecants
import Papers.WP.Proof.Geometry.NefMixedIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! Adjacent one-boundary coefficients and mixed intersections on the common WP geometry. -/

namespace WP

open Filter
open scoped _root_.Topology
open AlgebraicGeometry.MarkedCurves.StableReal.Joint (measuredCusp)
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
  (jointGeometry jointTheory joint_identifier)

/-- The coefficient of the length polynomial at twice the argument. -/
theorem actual_boundary_normalization (g k : ℕ) :
    bracketB jointTheory g k = (4:ℝ)^k * boundaryA jointTheory g k := by
  unfold boundaryA
  field_simp

theorem actual_quantitative_adjacent :
    (∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ k : ℕ, k < 3*g-2 →
      adjacentError jointTheory g k ≤ C*Real.rpow g (-1/8 : ℝ)) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 3, ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∀ k : ℕ, ε*g ≤ k → k < 3*g-2 →
        adjacentError jointTheory g k ≤ C*Real.rpow g (-1/4 : ℝ)) :=
  quantitative_adjacent jointTheory

theorem actual_adjacent_limit :
    ∀ ε : ℝ, 0 < ε → ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ k : ℕ, k < 3*g-2 →
      adjacentError jointTheory g k ≤ ε :=
  adjacent_limit jointTheory

theorem actual_adjacent_endpoint_limits :
    (∀ ks : ℕ → ℕ,
      (∀ᶠ g in atTop, ks g < 3*g-2) →
      Tendsto (fun g : ℕ => (ks g : ℝ)/g) atTop (𝓝 0) →
      Tendsto (fun g => boundaryA jointTheory g (ks g) / boundaryA jointTheory g (ks g+1))
        atTop (𝓝 4)) ∧
    (∀ ms : ℕ → ℕ,
      (∀ᶠ g in atTop, 1 ≤ ms g ∧ ms g ≤ 3*g-2) →
      Tendsto (fun g : ℕ => (ms g : ℝ)/g) atTop (𝓝 0) →
      Tendsto (fun g =>
        (boundaryA jointTheory g (3*g-2-ms g) / boundaryA jointTheory g (3*g-2-ms g+1)) /
          (4*Real.pi^2*g/(5*ms g))) atTop (𝓝 1)) :=
  adjacent_endpoint_limits jointTheory

theorem actual_mixedJ (g k : ℕ) (hg : 1 ≤ g) (hk : k ≤ 3 * g - 2) :
    mixedJ jointTheory g k = (jointGeometry.classes g 1).integral
      ((jointGeometry.classes g 1).kappa₁^(3*g-2-k)*(jointGeometry.classes g 1).psi 0^k) :=
  Geometry.mixedJ_eq_geometric_integral jointTheory
    jointGeometry.toIntersectionRealization g k hg hk

theorem actual_mixed_log_concavity (g k : ℕ) (hg : 1 ≤ g) (hk : 1 ≤ k) (ht : k < 3 * g - 2) :
    mixedJ jointTheory g (k-1)*mixedJ jointTheory g (k+1) ≤ mixedJ jointTheory g k^2 :=
  mixed_log_concavity jointTheory g k hg hk ht

theorem actual_mixedJ_ratio_monotone (g : ℕ) (hg : 1 ≤ g) :
    MonotoneOn (fun k => mixedJ jointTheory g k / mixedJ jointTheory g (k+1)) (Set.Iio (3*g-2)) :=
  Coefficients.mixedJ_ratio_monotone jointTheory g hg

theorem actual_top_anchor (g : ℕ) (hg : 1 ≤ g) :
    mixedJ jointTheory g (3*g-3) / mixedJ jointTheory g (3*g-2) = (12*(g:ℝ)^2-12*g+5)/5 ∧
    boundaryA jointTheory g (3*g-3) / boundaryA jointTheory g (3*g-2) =
      2*Real.pi^2*(12*(g:ℝ)^2-12*g+5)/(5*(6*(g:ℝ)-3)) :=
  top_anchor jointTheory g hg

private theorem cusp_one_model (g : ℕ) (hg : 1 ≤ g) :
    measuredCusp g 1 = volumeModel jointTheory g 1 := by
  rw [← joint_identifier.2.2.2.2.2.1]
  exact Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g 1 (by unfold Stable; omega)

theorem actual_bracket_differences : ∃ C : ℝ, 0 < C ∧
    ∀ g : ℕ, 1 ≤ g →
      bracketB jointTheory g 0 / measuredCusp g 1 = 1 ∧
      ∀ k : ℕ, k < 3*g-2 →
        0 ≤ bracketB jointTheory g k / measuredCusp g 1 -
          bracketB jointTheory g (k+1) / measuredCusp g 1 ∧
        bracketB jointTheory g k / measuredCusp g 1 -
          bracketB jointTheory g (k+1) / measuredCusp g 1 ≤ C*(k+1)/g := by
  obtain ⟨C,hC,h⟩ := bracket_differences jointTheory
  refine ⟨C,hC,fun g hg => ?_⟩
  rw [cusp_one_model g hg]
  exact h g hg

theorem actual_bottom_log_bound : ∃ C : ℝ, 0 < C ∧
    ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ k : ℕ, k ≤ 3*g-2 →
      0 ≤ Real.log (measuredCusp g 1 / bracketB jointTheory g k) ∧
      Real.log (measuredCusp g 1 / bracketB jointTheory g k) ≤
        C*(Real.log (g+1))^2+C*(k+1 : ℝ)^2/g := by
  obtain ⟨C,hC,g₀,h⟩ := bottom_log_bound jointTheory
  refine ⟨C,hC,max g₀ 1,fun g hg => ?_⟩
  rw [cusp_one_model g ((le_max_right _ _).trans hg)]
  exact h g ((le_max_left _ _).trans hg)

end WP
