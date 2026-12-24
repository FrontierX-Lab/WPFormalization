import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMixedSheets
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedColumn

/-! Local scalar readings of the mixed entries in the marked disk system. -/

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





local notation "q" => complexify (WP.dimension g (n + 1))


variable (i : Fin (finite hr).choose) (j : Fin (finite_base hr).choose)
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)


local notation "A" => sheets hr i j

variable (x : RealModel (WP.dimension g n))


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

structure Reading where
  value : Fin S.size → RealModel 1 → ℝ
  finite : ∀ k, Integrable (fun t => S.weight k k (axisR t) * value k t)
  change : ∀ i (l : (sheets hr i j).Item) k m w,
    let T := refineSlice hr i j x l S k
    w ∈ T.piece m → sheet (regular hr) D₀ U₀ V₀ β i j x a b l w =
      ((cover hr).normalized (arrows hr) i).realWeight
        ((sheets hr i j).slice x l w) * (fderiv ℝ (T.read m) w).det * value k (T.read m w)

open Classical in
def portion (t : RealModel 1) :=
  if h : t ∈ (A).active x l then
    S.portion k (position hr i j x ⟨(l,t),h⟩) * f₀ t
  else 0

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem portion_support :
    Function.support (portion hr i j x l S k β a b) ⊆ matched hr i j x l S k := by
  intro t ht
  change portion hr i j x l S k β a b t ≠ 0 at ht
  unfold portion at ht
  split at ht
  · rename_i h
    obtain ⟨v,hv,he⟩ := S.portion_support k (left_ne_zero_of_mul ht)
    refine ⟨h,axisR.symm v,?_⟩
    rw [matchesDisk,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hv,he⟩
  exact (ht rfl).elim

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
