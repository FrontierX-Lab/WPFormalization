import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneLimit

/-! Invariance of the determinant jump passes to the limit before imposing any end bounds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


variable {hr} (μ : SourceMetric hr) (ν : ℕ → SourceMetric hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

def limitingValue (i : Idx) (x : V) :=
  limUnder atTop (fun j => deligneValue (ν j) hW i x)

theorem limiting_invariant
    (ht : ∀ i, ∀ x ∈ smoothOpen hr i,
      Tendsto (fun j => deligneValue (ν j) hW i x) atTop (𝓝 (limitingValue ν hW i x))) :
    InvariantDifference hr 0 (limitingValue ν hW) := by
  intro a y hy hs
  have hl := ht _ y hs
  have hr' := ht _ _ ((smooth_arrow hr a hy).mp hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hl.sub tendsto_const_nhds)
    (hr'.sub tendsto_const_nhds) ?_
  exact Eventually.of_forall fun j => deligneValue_invariant (ν j) hW a y hy hs

variable {κ : Type} [Fintype κ]

theorem limiting_formula {hx : x ∈ smoothOpen hr i} {g : κ → ℂ → ℝ}
    (h : Regularizes μ ν hx g) :
    limitingValue ν hW i x = deligneValue μ hW i x + 2 * π ^ 2 * ∑ k, ∫ z, g k z :=
  (deligne_limit μ ν hW h).limUnder_eq

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
