import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoFirst
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointBridge

/-! The actual mixed coefficient in genus five after the first annulus has been removed. -/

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

variable {hr : 2 < 2 * 5 + 3} {a b : ℝ} (K : Drop.MeasuredCut hr 1 a)

def fifthSquareTest (ε s : ℝ) :=
  boxMoment (boundaryValue 5 2) (Function.Embedding.refl _) (fun _ => 1) (twoScales s) -
    K.pairSquare (Equiv.swap 0 1) 2 ε s

theorem fifth_first_removal (L : Drop.MeasuredCut hr 2 b)
    (hK : ActualReflection (stable_succ hr) K.J) (hN : GoodPotential (stable_succ hr) K.N)
    (hL : ActualReflection (stable_succ hr) L.J) (hM : GoodPotential (stable_succ hr) L.N)
    (ε : ℝ) :
    Tendsto (fun s => K.pairSquare (Equiv.swap 0 1) 2 ε s -
        jointMoment (g := 5) (n := 2) (by decide) fifthPairs (fun _ => 1) (twoScales s))
      (𝓝[>] 0) (𝓝 0) := by
  refine (K.pair_first_limit L (Equiv.swap 0 1) hK hN hL hM (by decide) ε).congr ?_
  intro s
  rw [(fifth_pair_density K hN s).2]
  rfl

theorem fifth_square_limit (hK : ActualReflection (stable_succ hr) K.J)
    (hN : GoodPotential (stable_succ hr) K.N) (ε : ℝ) :
    Tendsto (fifthSquareTest K ε) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi ^ 2) ^ 12 * mixedGap topologicalPsiTheory 5 [1,1] 12)) := by
  obtain ⟨L,hL,_,hM,_⟩ := common_sweeps hr (by decide) 2 K.positive K.small
  have h := fifth_pair_limit.sub (fifth_first_removal K L hK hN hL hM ε)
  rw [sub_zero] at h
  exact h.congr fun s => sub_sub_sub_cancel_right _ _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
