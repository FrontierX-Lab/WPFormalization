import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGrid
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseCorners
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyStartGap

/-! The actual WP annular mass and the compact curvature moment have the same limit. -/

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

open WP.Geometry.Cohomology
open Drop ManyCap JointCap OpenSmoothChartArrows
open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed Function
open MeasureTheory WP.External.TopPairing
attribute [local instance] finiteType

variable {g n m : ℕ} {hr : 2 < 2 * g + (n + m)} {t : Fin (n + m)} {a : ℝ}
    (e : Fin (m + 1) ↪ Fin n)
local notation "I₀" => Fin (Exists.choose (finite hr))
local notation "i₀" l:max => Cutoff.target (FiniteCover.piece (Drop.cover hr) l)
local notation "V" => RealModel (WP.dimension g (n + (m + 1)))

theorem many_annular_vanishing (hg : 3 ≤ g) (K : MeasuredCut hr t a)
    (hK : ActualReflection (stable_succ hr) K.J) (hN : GoodPotential (stable_succ hr) K.N)
    (k : Fin (m + 1) → ℕ) (hd : ∀ j, k j < WP.dimension g (n + (m + 1))) :
    Tendsto (fun s : ℝ => boxMoment (boundaryValue g n) e k (fun _ => s) -
      manyBase hg e K k s) (𝓝[>] 0) (𝓝 0) := by
  have hr₀ : 2 < 2 * g + n := by omega
  have hl : WP.dimension g n + 1 ≤ WP.dimension g (n + (m + 1)) := by
    unfold WP.dimension
    omega
  have hc := HighCap.grid_limit (s := fun (s : ℝ) (_ : Fin (m + 1)) => s)
    (l := 𝓝[>] (0 : ℝ)) e k hl (fun _ => tendsto_id)
  rw [joint_grid hr₀ K.N K.height K.bound e 1] at hc
  have hp := joint_corner_limit e hg K hK hN 1 k hd
  have hz := hc.sub hp
  rw [sub_self] at hz
  exact hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
