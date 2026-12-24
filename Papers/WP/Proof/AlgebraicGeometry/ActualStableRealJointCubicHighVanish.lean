import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighBoth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapActual

/-! The full geometric and compact moments have zero difference at any admissible bidegree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

attribute [local instance] finiteType
open Sparse Sparse.Cubic.JointCap Physical.Weak Forget.Descent WP.External.TopPairing
variable {g n : ℕ} {hr : 2 < 2 * g + n} {t u : Fin n} {a b : ℝ}
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₂" => WP.dimension g (n + 2)
local notation "V" => RealModel d₂
local notation "J₂" => Index (families h₂)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "τ" => swapFresh n
local notation "S₀" => arrows h₁
local notation "V₀" => cover h₁
local notation "b₀" => Fin (Exists.choose (finite h₁))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "J₀" => SmoothCurves.rotation d₂
variable (K : MeasuredCut (stable_succ hr) t.succ a) (L : MeasuredCut (stable_succ hr) u.succ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y
variable {i j : Index (families (stable_succ (stable_succ hr)))}
    {x : RealModel (WP.dimension g (n + 2))}

local notation "W₂" => heightWeight (hr := h₁)


open Function Sweep WP.Analysis.DifferentialPolynomials
open Sparse.Cubic Sparse.Cubic.HighCap

theorem high_pair_vanishing (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (htu : t ≠ u) (p q : ℕ) (hp : p < d₂) (hq : q < d₂) :
    Tendsto (fun s => boxMoment (boundaryValue g n) (axes htu) ![p,q] ![s,s ^ 2] -
      L.pairHighBase τ t.succ p q s) (𝓝[>] 0) (𝓝 0) := by
  have h := K.high_pair_limit (hr := hr) L hK hN hL hM p q hp hq 1 1
  have h' := actual_two_scales hr htu K p q 1 1
  have h₀ : Tendsto (fun s => boxMoment (boundaryValue g n) (axes htu) ![p,q] ![s,s ^ 2] -
      L.pairHighCap τ t.succ p q 1 s) (𝓝[>] 0) (𝓝 0) := by
    have cancel {f : ℝ → ℝ} {x : ℝ} (hx : Tendsto f (𝓝[>] 0) (𝓝 (x - x))) :
        Tendsto f (𝓝[>] 0) (𝓝 0) := by rwa [sub_self] at hx
    exact cancel (h'.sub h)
  have hh := h₀.add (L.pair_high_first_limit K τ hL hM hK hN p q hp 1)
  simpa only [zero_add,sub_add_sub_cancel] using hh

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
