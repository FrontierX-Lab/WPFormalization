import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropLines

/-! The three relative integral tests on the chosen stabilization atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr

variable (D : Subdivision (WP.dimension g (n + 1))
  (finite hr).choose (finite_base hr).choose)

def moments {L : OpenComplexLineFrames (realDiagram S₀)}
    (c : OpenComplexLineConnection (realDiagram S₀) L) (r : ℝ) : Prop :=
  ∀ j, ∀ᵐ x, (∑ i, ∫ y, verticalDensity D₀ V₀ D c.curvature i j (x,y) ∂parameterMeasure) =
    r * ((baseCover hr).normalized R₀ j).realWeight x

def matrix : Prop := MatrixTest D₀ V₀ U₀ D
  ((realDiagram S₀).wedge (C₀ 0).curvature (C₀ 0).curvature)
    (logarithmicConnection hr).curvature

theorem from_fibres
    (Z : zeroFrames hr) (L : LogIso T₀ (frames hr) (logFrames hr))
    (J : Aligned (markedProjection hr).map U₀ V₀ D D₀) (ho : Oriented D)
    (hs : ∀ i, moments hr D (exceptionConnection (connections hr) C₀ T₀ i) 1)
    (hd : moments hr D (C₀ 0) (2 * (g : ℝ) - 2 + n))
    (hq : matrix hr D) : GermForgetful g n :=
  criterion hr Z L (fun i => J.of_vertical (F := T₀) (hr := hr) ho _ 1 (hs i))
    (J.of_vertical (F := T₀) (hr := hr) ho _ _ hd)
    (J.of_curvature (F := T₀) (hr := hr) ho C₀ Z₀ hq)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
