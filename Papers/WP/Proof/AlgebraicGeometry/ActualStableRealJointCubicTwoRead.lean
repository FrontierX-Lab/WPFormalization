import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoFifth

/-! Test the full geometric recurrence directly on the surviving compact curvature integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Boundary

variable {hr : 2 < 2 * 5 + 3} {a : ℝ} (K : Drop.MeasuredCut hr 1 a)

theorem geometric_dvv_iff_square (hK : ActualReflection (stable_succ hr) K.J)
    (hN : GoodPotential (stable_succ hr) K.N) (ε : ℝ) :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
    Tendsto (fifthSquareTest K ε) (𝓝[>] 0) (𝓝 0) ∧ ∀ g : ℕ, 6 ≤ g → Slope.MixedTests g := by
  rw [geometric_dvv_iff_six]
  refine and_congr ?_ Iff.rfl
  have he := fifth_square_limit K hK hN ε
  constructor
  · intro h
    rw [h,mul_zero] at he
    exact he
  intro h
  exact (mul_eq_zero.mp (tendsto_nhds_unique he h)).resolve_left (by positivity)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
