import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskLogEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMovingCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMovingCover
/-! Local equations suffice to separate the actual fresh curvature. -/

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

local notation "J₀" => Fin S.size → Model ee → ℂ
local notation "dsk" r => closedBall (0 : ℂ) (Forget.Fibre.Disk.r (S.disk r))
local notation "atMark" r => markedSheet S hx r

def freshEquations (a b : J₀) :=
  S.LogEquations R₀ hx D₀ (atlas hr) (atlas hr₁) (freshMetric hr) a b

def freshLog (a b : J₀) (r : Fin S.size) :=
  Forget.Fibre.quotientLog (freshMetric hr) (S.patch r).i (a r) (b r)

def disjointEquations (a b c d : J₀) : Prop :=
  ∀ r z, z ∈ (dsk r) →
    (a r ((atMark r) (p₀, z)) ≠ 0 ∧ b r ((atMark r) (p₀, z)) ≠ 0) ∨
    (c r ((atMark r) (p₀, z)) ≠ 0 ∧ d r ((atMark r) (p₀, z)) ≠ 0)

def realizesLog (φ : ℝ → ℝ) (a b : J₀) (f : Relative.Field (movingCover S hx)) : Prop :=
  ∀ r z, z ∈ (dsk r) →
    f.val r =ᶠ[𝓝 (p₀, z)] (φ ∘ freshLog S a b r) ∘ (atMark r)

set_option maxHeartbeats 1500000 in
-- The actual Hermitian data are transported through the moving cover and the source atlas.
theorem fresh_separation {a b c d : J₀}
    (h : freshEquations S hx a b) (h' : freshEquations S hx c d)
    (hp : disjointEquations S hx a b c d) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      ∃ s t : Relative.Field (movingCover S hx),
        (movingCover S hx).Separate s (freshCurvature S hx) t ∧
        realizesLog S hx φ a b s ∧ realizesLog S hx φ c d t := by
  exact S.paired_equations R₀ hx D₀ (atlas hr) (atlas hr₁) (freshMetric hr)
    h h' hp (freshCurvature S hx) (fun r _ hz => fresh_eq S hx r hz)
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
