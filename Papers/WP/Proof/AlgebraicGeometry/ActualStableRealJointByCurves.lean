import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFibreView

/-! The remaining fibre calculations on the fixed disintegration. -/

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


theorem fresh
    (ha : ∀ j, ∀ᵐ x, ∃ A : FibreView hr j x,
      A.charts.degree (C₀ 0) = 2 * (g : ℝ) - 2 + n) :
    HasDegree T₀ U₀ V₀ (C₀ 0) (2 * (g : ℝ) - 2 + n) := by
  apply (aligned hr).of_vertical (F := T₀) (hr := hr) (oriented hr) (C₀ 0) _
  intro j
  filter_upwards [ha j] with x hx
  obtain ⟨A,hA⟩ := hx
  exact (A.compare (C₀ 0).curvature).trans
    (congrArg (· * ((baseCover hr).normalized R₀ j).realWeight x) hA)

theorem by_curves (L : logComparison hr)
    (c : AtlasUnion.Connections S₀) (t : AtlasUnion.LogConnection R₀ (frames hr))
    (ξ : (realDiagram S₀).forms 3) (η : (realDiagram R₀).forms 1)
    (hs : ∀ i : Fin n, ∀ j, ∀ᵐ x, ∃ A : FibreView hr j x, A.simple hr i)
    (hd : ∀ j, ∀ᵐ x, ∃ A : FibreView hr j x,
      A.charts.degree (C₀ 0) = 2 * (g : ℝ) - 2 + n)
    (hq : MatrixTest D₀ V₀ U₀ (division hr)
      ((realDiagram S₀).wedge (c 0).curvature (c 0).curvature + (realDiagram S₀).differential 3 ξ)
      (t.curvature + (realDiagram R₀).differential 1 η)) : GermForgetful g n :=
  criterion hr (alongZeros hr) (logIso hr L)
    (fun i => exceptional hr i (hs i)) (fresh hr hd)
    (square_with hr (division hr) (aligned hr) (oriented hr) c t ξ η hq)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
