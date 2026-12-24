import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFamilyCover
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplayAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedLateral

/-! The moving disk cover on the actual joint atlas and its central weights. -/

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


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Moving.FibreIntegral.Relative.Density

local notation "dd" => WP.dimension g n
local notation "ee" => WP.dimension g (n + 1)
local notation "p₀" => complexify dd x
variable (hx : complexify (WP.dimension g n) x ∈
  (domains hr ((baseCover hr).normalized (comparisons hr) j).target).coordinates.domain)

def movingCover : Relative.Cover (Fin S.size) (Hermitian.J dd) (p₀) :=
  S.familyCover R₀ hx D₀ (atlas hr) (atlas hr₁)

local notation "C" => movingCover S hx

theorem moving_weight (r : Fin S.size) (t : ℂ) :
    (C).weight r r (p₀,t) = S.weight r r t :=
  S.family_weight R₀ hx D₀ (atlas hr) (atlas hr₁) _ _ _

def lateralEquation (K : Curvature (movingCover S hx))
    (α : (realDiagram (arrows hr)).forms 2) : Prop :=
  ∀ i (l : (sheets hr i j).Item) k m w,
    let T := refineSlice hr i j x l S k
    w ∈ T.piece m →
    ∃ M : RealModel dd →L[ℝ] ℂ,
      pulledTwo (F := (markedProjection hr).map) D₀ U₀ V₀ i j x α l w =
        (K.form k (p₀,axisR (T.read m w))).compContinuousLinearMap
          (Mixed.affineFrame (hr := hr) (j := j) (x := x) (fderiv ℝ (T.read m) w) M)
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
