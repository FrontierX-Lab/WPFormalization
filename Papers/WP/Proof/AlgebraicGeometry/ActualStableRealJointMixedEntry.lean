import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHorizontal

/-! Read the local curvature square on the same parameter plane as the sheets. -/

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


variable {S : Forget.Fibre.System (forget hr) (targetCurve hr j x)} (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]


variable (v : RealModel 1)
variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
local notation "R₁" => refineSlice hr i j x l S k


namespace Mixed

variable {β : (realDiagram (arrows hr)).forms 4} {a b : Fin (2 * WP.dimension g n)}

local notation "f₀" => sheet (regular hr) D₀ U₀ V₀ β i j x a b l


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
variable {d : ℕ} {f : Model d → ℝ} {p : Model d}
    (Y : Symbol f p) (u v₀ : Model d)


def entry (r : Y.Index) (z : ℂ) : ℝ :=
  letI := Y.finite
  let form := Y.curvature.form r (p,z)
  actualRealContinuousWedge 2 2 form form
    ![hor u,hor v₀,ver (Model d) 1,ver (Model d) Complex.I]

def pointWeight (r : Y.Index) (z : ℂ) :=
  letI := Y.finite
  Y.cover.weight r r (p,z)

theorem plane_finite (r : Y.Index) :
    Integrable (fun t => pointWeight Y r (axisR t) * entry Y u v₀ r (axisR t)) := by
  let _ := Y.finite
  exact (Complex.volume_preserving_equiv_pi.symm _).integrable_comp_of_integrable
    (Y.integrable u v₀ r)

theorem plane_integral {N : ℕ} (e : Fin N ≃ Y.Index) :
    (∑ r, ∫ t, pointWeight Y (e r) (axisR t) * entry Y u v₀ (e r) (axisR t)) =
      Y.integral u v₀ := by
  let _ := Y.finite
  unfold Symbol.integral
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun r _ =>
    (Complex.volume_preserving_equiv_pi.symm _).integral_comp'
      (Y.cover.square Y.curvature u v₀ (e r))

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
