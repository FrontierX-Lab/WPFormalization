import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPieceIndex

/-! The occupied pieces above a disk coordinate are indexed by its finite lifted parameters. -/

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

variable (hv : axisR v ∈ ball 0 (S.disk k).small.r) (he : B.point = (S.disk k).point (axisR v))

include hv he in
theorem slot_exists (t : Located hr i j x B) :
    let a := t.val.val
    let R := refineSlice hr i j x a.1 S k
    ∃! m, a.2 ∈ R.piece m ∧ R.read m a.2 = v :=
  part_unique hr i j x _ S k v t.val.property ⟨hv,he.symm.trans t.property⟩

def slot (hv : axisR v ∈ ball 0 (K₀).small.r) (he : B.point = (K₀).point (axisR v))
    (t : Located hr i j x B) : (A).Item × ℕ :=
  (t.val.val.1,(slot_exists hr i j x S k v B hv he t).choose)

theorem slot_amount (t : Located hr i j x B) :
    partWeight hr i j x S k v (slot hr i j x S k v B hv he t) = sliceWeight hr i j x B t := by
  obtain ⟨hw,hr'⟩ := (slot_exists hr i j x S k v B hv he t).choose_spec.1
  exact (congrArg ((refineSlice hr i j x t.val.val.1 S k).amount _) hr'.symm).trans
    ((refineSlice hr i j x t.val.val.1 S k).amount_at _ hw)

theorem slot_injective : Function.Injective (slot hr i j x S k v B hv he) := by
  rintro ⟨⟨⟨l,y⟩,hy⟩,ey⟩ ⟨⟨⟨m,z⟩,hz⟩,ez⟩ h
  have h₀ : l = m := congrArg Prod.fst h
  subst m
  obtain ⟨ha,hb⟩ := (slot_exists hr i j x S k v B hv he ⟨⟨(l,y),hy⟩,ey⟩).choose_spec.1
  obtain ⟨hc,hd⟩ := (slot_exists hr i j x S k v B hv he ⟨⟨(l,z),hz⟩,ez⟩).choose_spec.1
  have hm := congrArg Prod.snd h
  unfold slot at hm
  dsimp only at hm
  rw [hm] at ha hb
  have he' : y = z := ((refineSlice hr i j x l S k).valid _).1 ha hc (hb.trans hd.symm)
  subst z
  rfl
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
