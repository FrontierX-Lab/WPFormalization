import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointReadGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneRealRead
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPointPortion

/-! Local single-valued changes of variables into a given disk of the compact curve. -/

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
local notation "H" => Clutch.Contract.stableSystem hr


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

def matchesDisk (w : RealModel 1) (hw : w ∈ (A).active x l) (v : RealModel 1) :=
  axisR v ∈ ball 0 (K₀).small.r ∧
    (K₀).point (axisR v) = position hr i j x ⟨(l,w),hw⟩

def matched : Set (RealModel 1) := {w | ∃ (hw : w ∈ (A).active x l) (v : RealModel 1),
  matchesDisk hr i j x l S k w hw v}

variable [Smooth (targetCurve hr j x).prestable.projection]

def fits (U : Set (RealModel 1)) (r : RealModel 1 → RealModel 1) : Prop :=
  Set.InjOn r U ∧ ∀ w ∈ U,
    DifferentiableAt ℝ r w ∧ 0 ≤ (fderiv ℝ r w).det ∧
    ∃ hw : w ∈ (A).active x l, matchesDisk hr i j x l S k w hw (r w) ∧
      ∀ β : (realDiagram S₀).forms 2, (A).pull β x l w =
        (fderiv ℝ r w).det * (P₀).pull β k (axisR (r w)) ![1,Complex.I]

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem match_unique (hw : w ∈ (A).active x l) {u v : RealModel 1}
    (hu : matchesDisk hr i j x l S k w hw u) (hv : matchesDisk hr i j x l S k w hw v) : u = v :=
  axisR.injective ((K₀).small.inj (ball_subset_closedBall hu.1) (ball_subset_closedBall hv.1)
    (hu.2.trans hv.2.symm))

theorem fits_subset {U : Set (RealModel 1)} {r : RealModel 1 → RealModel 1}
    (h : fits hr i j x l S k U r) : U ⊆ matched hr i j x l S k := by
  intro t ht
  obtain ⟨hw,hp,_⟩ := (h.2 t ht).2.2
  exact ⟨hw,r t,hp⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
