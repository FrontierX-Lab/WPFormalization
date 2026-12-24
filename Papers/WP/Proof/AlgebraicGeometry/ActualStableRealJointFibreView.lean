import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPlaneDegree

/-! Relate fibre presentations to the actual degree of the exceptional class. -/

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


local notation "B₀" => division hr

def fibreRead (β : (realDiagram S₀).forms 2)
    (j : Fin (finite_base hr).choose) (x : RealModel (WP.dimension g n)) :=
  ∑ i, ∫ y, verticalDensity D₀ V₀ B₀ β i j (x,y) ∂parameterMeasure

structure FibreView (j : Fin (finite_base hr).choose) (x : RealModel (WP.dimension g n)) where
  size : ℕ
  disks : Cover (Fin size)
  charts : Parametrization disks (realDiagram S₀)
  compare : ∀ β : (realDiagram S₀).forms 2,
    fibreRead hr β j x = charts.integral β * ((baseCover hr).normalized R₀ j).realWeight x

variable {j : Fin (finite_base hr).choose} {x : RealModel (WP.dimension g n)}
    (A : FibreView hr j x)

def FibreView.simple (t : Fin n) : Prop :=
  ∃ i, A.disks.weight i i =ᶠ[𝓝 (0 : ℂ)] 1 ∧
    AnalyticAt ℂ (q ∘ A.charts.param i) 0 ∧
    Projection.collides H (source hr) (A.charts.index i) t (q (A.charts.param i 0)) ∧
    deriv ((forget hr).density (A.charts.index i) t ∘ (q ∘ A.charts.param i)) 0 ≠ 0 ∧
    ∀ k z, z ∈ tsupport (A.disks.weight k k) →
      Projection.collides H (source hr) (A.charts.index k) t (q (A.charts.param k z)) →
        k = i ∧ z = 0

theorem FibreView.one (t : Fin n) (hs : A.simple hr t) :
    fibreRead hr (E₀ t).curvature j x = 1 * ((baseCover hr).normalized R₀ j).realWeight x := by
  obtain ⟨i,hw,ha,hz,hd,hn⟩ := hs
  rw [A.compare]
  exact congrArg (· * ((baseCover hr).normalized R₀ j).realWeight x)
    (plane_degree hr A.charts t i hw ha hz hd hn)

theorem exceptional (t : Fin n)
    (ha : ∀ j, ∀ᵐ x, ∃ A : FibreView hr j x, A.simple hr t) :
    HasDegree T₀ U₀ V₀ (E₀ t) 1 := by
  apply (aligned hr).of_vertical (F := T₀) (hr := hr) (oriented hr) (E₀ t) 1
  intro k
  filter_upwards [ha k] with y hy
  obtain ⟨B,hB⟩ := hy
  exact B.one hr t hB
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
