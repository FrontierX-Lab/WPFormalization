import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeComponents
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! Logarithmic rates for the measured cusp volumes, including the full stable diagonal. -/

namespace WP

open Filter Task2.CoefficientsWindows
open scoped _root_.Topology
open AlgebraicGeometry.MarkedCurves.StableReal.Joint (measuredCusp)
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
  (jointGeometry jointTheory joint_identifier)

noncomputable def measuredNormalizedVolume (g n : ℕ) : ℝ :=
  measuredCusp g n / ((2*g+n-3).factorial*(4*Real.pi^2)^(2*g+n-3))

theorem actual_full_diagonal_chain :
    (∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ g n : ℕ, Stable g n → N≤2*g+n →
      |Real.log (measuredNormalizedVolume g n)-((2*(g : ℝ)+n)/2)*
        chainProfile ((n : ℝ)/(2*g+n))| ≤ ε*(2*g+n)) ∧
    (∀ ε : ℝ, 0<ε → ∃ G₀ : ℕ, ∀ N : ℕ, G₀≤N → 2≤N →
      ∀ j : ℕ, j≤N →
        |Real.log (measuredCusp (N-j) (2*j)/measuredCusp N 0)/(N : ℝ)-
          chainProfile ((j : ℝ)/N)| ≤ ε) := by
  simpa only [geometricNormalizedVolume, measuredNormalizedVolume, joint_identifier.2.2.2.2.2.1]
    using geometric_full_diagonal_chain jointTheory jointGeometry

theorem actual_large_genus_diagonal :
    ∀ ε : ℝ, 0<ε → ∃ g₀ : ℕ, 2≤g₀ ∧ ∀ g : ℕ, g₀≤g → ∀ n : ℕ,
      |Real.log (measuredNormalizedVolume g n)-((2*(g : ℝ)+n)/2)*
        chainProfile ((n : ℝ)/(2*g+n))|≤ε*(2*g+n) := by
  simpa only [geometricNormalizedVolume, measuredNormalizedVolume, joint_identifier.2.2.2.2.2.1]
    using geometric_large_genus_diagonal jointTheory jointGeometry

theorem actual_diagonal_accumulated_error :
    ∃ C : ℝ, 0<C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      (∀ g : ℕ, 0≤ε g) ∧ ∀ g : ℕ, 2≤g → ∀ n : ℕ,
        |Real.log (measuredNormalizedVolume g n)-
          Real.log (measuredNormalizedVolume g 0)-
          (∑ j ∈ Finset.range n, WP.Analysis.chainCuspLogProfile ((j : ℝ)/g))|≤
            (n : ℝ)*ε g+C*(1+Real.log (1+(n : ℝ)/g)) := by
  simpa only [geometricNormalizedVolume, measuredNormalizedVolume, joint_identifier.2.2.2.2.2.1]
    using geometric_diagonal_accumulated_error jointTheory jointGeometry

end WP
