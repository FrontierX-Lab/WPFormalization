import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDisintegration
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionLocalization

/-! Collision degrees using representatives supported about the marked sections. -/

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


local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀

def localized (i : Fin n) (ε : ℝ) :=
  (W₀ i).nearZero (sectionAt hr i) (E₀ i) ε

theorem supported (i : Fin n) {ε : ℝ} (he : 0 < ε)
    {j : Index (families hr₁)} {x : RealModel (WP.dimension g (n + 1))}
    (hx : x ∈ (realDiagram S₀).chart j)
    (hc : (localized hr i ε).curvature.val j x ≠ 0) :
    (W₀ i).squared (sectionAt hr i) j x ≤ ε / 2 :=
  le_of_not_gt fun h => hc ((W₀ i).nearZero_curvature (sectionAt hr i) (E₀ i) he hx h)

theorem local_degree (i : Fin n) (ε : ℝ)
    (hs : moments hr (division hr) (localized hr i ε) 1) :
    HasDegree T₀ U₀ V₀ (E₀ i) 1 :=
  (degree_change T₀ U₀ V₀ (E₀ i) (localized hr i ε) 1).mpr
    ((aligned hr).of_vertical (F := T₀) (hr := hr) (oriented hr) (localized hr i ε) 1 hs)

theorem by_collision (L : logComparison hr)
    (b c : AtlasUnion.Connections S₀) (t : AtlasUnion.LogConnection R₀ (frames hr))
    (ξ : (realDiagram S₀).forms 3) (η : (realDiagram R₀).forms 1)
    (hs : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ moments hr (division hr) (localized hr i ε) 1)
    (hd : moments hr (division hr) (b 0) (2 * (g : ℝ) - 2 + n))
    (hq : MatrixTest D₀ V₀ U₀ (division hr)
      ((realDiagram S₀).wedge (c 0).curvature (c 0).curvature + (realDiagram S₀).differential 3 ξ)
      (t.curvature + (realDiagram R₀).differential 1 η)) : GermForgetful g n :=
  criterion hr (alongZeros hr) (logIso hr L)
    (fun i => (hs i).elim fun ε h => local_degree hr i ε h.2)
    (marked_degree hr (division hr) (aligned hr) (oriented hr) b 0 _ hd)
    (square_with hr (division hr) (aligned hr) (oriented hr) c t ξ η hq)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
