import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSheetSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedAxis

/-! A relative tangent frame and equality of curvature two-forms suffice on every sheet. -/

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

variable {f : Model (WP.dimension g n) → ℝ} {p : Model (WP.dimension g n)}
    (Y : Symbol f p) (e : Fin S.size ≃ Y.Index) (α : (realDiagram (arrows hr)).forms 2)
local notation "dd" => WP.dimension g n
local notation "ee" => WP.dimension g (n + 1)
local notation "ε" => Pi.basisFun ℝ (Fin 2)

def frameTest : Prop :=
  (∀ r z, S.weight r r z = pointWeight Y (e r) z) ∧
  ∀ i (l : (sheets hr i j).Item) k m w,
    let T := refineSlice hr i j x l S k
    w ∈ T.piece m →
    ∃ R : RealModel ee →L[ℝ] Model dd × ℂ,
      (∀ t, (R (Collision.FibrePatch.horizontal D₀ t)).1 =
        along R₀ ((baseCover hr).normalized R₀ j).target x t) ∧
      (∀ t, R (Collision.FibrePatch.vertical D₀ t) =
        ver (Model dd) (axisR (fderiv ℝ (T.read m) w (ε t)))) ∧
      pulledTwo (F := (markedProjection hr).map) D₀ U₀ V₀ i j x α l w =
        (localForm Y (e k) (axisR (T.read m w))).compContinuousLinearMap R

theorem frame_compatible (h : frameTest S Y e α) (r s : Fin (2 * dd)) :
    compatible S ((realDiagram S₀).wedge α α) r s Y
      (along R₀ (Dst).target x r) (along R₀ (Dst).target x s) e := by
  refine ⟨h.1,?_⟩
  intro i l k m w T hw
  obtain ⟨R,hu,hv,he⟩ := h.2 i l k m w hw
  have ha := ((T.valid m).2 w hw).2.2.1
  rw [sheet_square (regular hr) D₀ U₀ V₀ i j x r s α l w ha,he]
  rw [real_entry Y _ _ _ _ R (fderiv ℝ (T.read m) w) _ _ _ _
    (hu r) (hu s) (hv 0) (hv 1),mul_assoc]
  rfl

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
