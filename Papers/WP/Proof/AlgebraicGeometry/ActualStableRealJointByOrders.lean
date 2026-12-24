import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointByCurves
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneOrderSum

/-! The signed divisor formula on the new marked line. -/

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


open Pieces.Moving.FibreIntegral.Plane


local notation "q" => complexify (WP.dimension g (n + 1))
local notation "H" => Clutch.Contract.stableSystem hr



def signedOrders (j : Fin (finite_base hr).choose)
    (x : RealModel (WP.dimension g n)) : Prop :=
  ∃ (A : FibreView hr j x) (B : A.charts.Divisor (markedLine S₀ 0)),
    ∑ i, (B.order i : ℝ) = 2 * (g : ℝ) - 2 + n

theorem fresh_from_orders (j : Fin (finite_base hr).choose)
    (x : RealModel (WP.dimension g n)) (h : signedOrders hr j x) :
    ∃ A : FibreView hr j x, A.charts.degree (C₀ 0) = 2 * (g : ℝ) - 2 + n := by
  obtain ⟨A,B,hB⟩ := h
  exact ⟨A,(B.degree_eq_sum (C₀ 0)).trans hB⟩

theorem by_orders (L : logComparison hr)
    (c : AtlasUnion.Connections S₀) (t : AtlasUnion.LogConnection R₀ (frames hr))
    (ξ : (realDiagram S₀).forms 3) (η : (realDiagram R₀).forms 1)
    (hs : ∀ i : Fin n, ∀ j, ∀ᵐ x, ∃ A : FibreView hr j x, A.simple hr i)
    (hd : ∀ j, ∀ᵐ x, signedOrders hr j x)
    (hq : MatrixTest D₀ V₀ U₀ (division hr)
      ((realDiagram S₀).wedge (c 0).curvature (c 0).curvature + (realDiagram S₀).differential 3 ξ)
      (t.curvature + (realDiagram R₀).differential 1 η)) : GermForgetful g n :=
  by_curves hr L c t ξ η hs (fun j => (hd j).mono fun x hx => fresh_from_orders hr j x hx) hq
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
