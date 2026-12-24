import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCorrectedDrop
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMarkedDegree

/-! Project via ordinary marked lines and corrected representatives on a fixed family. -/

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

theorem from_representatives (Z : zeroFrames hr) (L : logComparison hr)
    (J : Aligned (markedProjection hr).map U₀ V₀ D D₀) (ho : Oriented D)
    (b c : AtlasUnion.Connections S₀) (t : AtlasUnion.LogConnection R₀ (frames hr))
    (ξ : (realDiagram S₀).forms 3) (η : (realDiagram R₀).forms 1)
    (hs : ∀ i : Fin n, moments hr D (b i.succ) 1)
    (hd : moments hr D (b 0) (2 * (g : ℝ) - 2 + n))
    (hq : MatrixTest D₀ V₀ U₀ D
      ((realDiagram S₀).wedge (c 0).curvature (c 0).curvature + (realDiagram S₀).differential 3 ξ)
      (t.curvature + (realDiagram R₀).differential 1 η)) : GermForgetful g n :=
  criterion hr Z (logIso hr L)
    (fun i => retained_one hr D J ho b i (hs i))
    (marked_degree hr D J ho b 0 _ hd)
    (square_with hr D J ho c t ξ η hq)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
