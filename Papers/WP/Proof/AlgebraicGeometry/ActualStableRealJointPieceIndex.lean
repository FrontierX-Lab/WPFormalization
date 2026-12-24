import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPieceAbsolute

/-! At a fixed disk coordinate each lift belongs to exactly one measurable piece. -/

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
local notation "T" => refineSlice hr i j x l S k

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem reaches (hv : axisR v ∈ ball 0 (K₀).small.r) :
    ∃ b : Forget.Fibre.Lift hr B₀, b.point = (K₀).point (axisR v) := by
  let D := S.patch k
  have ht := ball_subset_closedBall (ball_subset_ball (K₀).small_lt.le hv)
  exact ⟨(G₀).fixed D.i (D.lands (axisR v))
    (eqToHom (congrArg ((domains hr).curve ((G₀).onIndex D.i)) (D.projects _ ht)) ≫ D.u),
    D.position _ ht⟩

def partWeight (p : (A).Item × ℕ) :=
  (refineSlice hr i j x p.1 S k).amount p.2 v

theorem part_nonneg (p : (A).Item × ℕ) :
    0 ≤ partWeight hr i j x S k v p :=
  (refineSlice hr i j x p.1 S k).amount_nonneg p.2 v

theorem part_unique (hw : w ∈ (A).active x l)
    (hy : matchesDisk hr i j x l S k w hw v) :
    ∃! m, w ∈ (T).piece m ∧ (T).read m w = v := by
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp ((T).cover ⟨hw,v,hy⟩)
  obtain ⟨_,he,_⟩ := (((T).valid m).2 w hm).2.2
  refine ⟨m,⟨hm,match_unique hr i j x l S k hw he hy⟩,?_⟩
  intro a ha
  exact Classical.byContradiction fun h => Set.disjoint_left.mp ((T).disjoint h) ha.1 hm
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
