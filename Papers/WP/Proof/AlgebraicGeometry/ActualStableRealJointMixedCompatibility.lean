import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedEntry

/-! Local entry compatibility determines the integral, without a global integration condition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} {hr : 2 < 2 * g + n}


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





local notation "q" => complexify (WP.dimension g (n + 1))


variable (i : Fin (Drop.finite hr).choose) {j : Fin (finite_base hr).choose}
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)


local notation "A" => sheets hr i j

variable {x : RealModel (WP.dimension g n)}


local notation "B₀" =>
  Pieces.curve (domains hr) (Cutoff.target Dst) (complexify (WP.dimension g n) x)
local notation "G₀" => forget hr
local notation "I₀" => Cutoff.target Src

variable (l : (sheets hr i j).Item) {w z : RealModel 1}


open Metric


variable (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]


variable (v : RealModel 1)
variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
local notation "R₁" => refineSlice hr i j x l S k


namespace Mixed

variable (β : (realDiagram (arrows hr)).forms 4) (a b : Fin (2 * WP.dimension g n))

local notation "f₀" => sheet (regular hr) D₀ U₀ V₀ β i j x a b l


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
variable {d : ℕ} {f : Model d → ℝ} {p : Model d}
    (Y : Symbol f p) (u v₀ : Model d)


def compatible (e : Fin S.size ≃ Y.Index) : Prop :=
  (∀ r z, S.weight r r z = pointWeight Y (e r) z) ∧
  ∀ i (l : (sheets hr i j).Item) k m w,
    let T := refineSlice hr i j x l S k
    w ∈ T.piece m → sheet (regular hr) D₀ U₀ V₀ β i j x a b l w =
      ((cover hr).normalized (arrows hr) i).realWeight
        ((sheets hr i j).slice x l w) * (fderiv ℝ (T.read m) w).det *
        entry Y u v₀ (e k) (axisR (T.read m w))

variable {e : Fin S.size ≃ Y.Index}
    (h : compatible S β a b Y u v₀ e)

def from_entry : Reading hr j x S β a b where
  value r t := entry Y u v₀ (e r) (axisR t)
  finite := fun r => by
    simp_rw [h.1]
    exact plane_finite Y u v₀ (e r)
  change := h.2

include h in
theorem column_integral (hx : (Dst).realWeight x ≠ 0) :
    columnSum (regular hr) D₀ U₀ V₀ β j x a b = Y.integral u v₀ := by
  refine ((from_entry S β a b Y u v₀ h).column hx).trans ?_
  refine Eq.trans ?_ (plane_integral Y u v₀ e)
  apply Finset.sum_congr rfl
  intro r _
  change (∫ t, S.weight r r (axisR t) * entry Y u v₀ (e r) (axisR t)) = _
  simp_rw [h.1]

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
