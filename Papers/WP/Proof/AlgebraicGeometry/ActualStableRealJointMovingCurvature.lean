import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMovingCover
/-! Use the Hermitian metric of the original cotangent connection on the joint atlas. -/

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

def freshMetric (hr : 2 < 2 * g + n) : Hermitian.Metric (Pieces.line (arrows hr) 0) :=
  (cover hr).cutoffs.metric (arrows hr) 0

def markedSheet (r : Fin S.size) : Model dd × ℂ → Model ee :=
  (S.patch r).sheet R₀ hx D₀ (atlas hr) (atlas hr₁)

def freshRead (r : Fin S.size) (z : ℂ) (u v : Model dd × ℂ) :=
  Forget.Fibre.readMetric (freshMetric hr) (S.patch r).i (markedSheet S hx r) (p₀,z) u v

theorem fresh_exists : ∃ K : Curvature (movingCover S hx), ∀ r z,
    z ∈ closedBall (0 : ℂ) (S.disk r).r →
      ∀ u v, coefficients (K.form r) u v (p₀,z) = freshRead S hx r z u v :=
  S.exists_curvature R₀ hx D₀ (atlas hr) (atlas hr₁) (freshMetric hr)

def freshCurvature : Curvature (movingCover S hx) := (fresh_exists S hx).choose

theorem fresh_eq (r : Fin S.size) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (S.disk r).r)
    (u v : Model dd × ℂ) :
    coefficients ((freshCurvature S hx).form r) u v (p₀,z) = freshRead S hx r z u v :=
  (fresh_exists S hx).choose_spec r z hz u v
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
