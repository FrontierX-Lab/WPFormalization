import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiftSlot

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

theorem occupied (p : (A).Item × ℕ)
    (hp : p ∉ Set.range (slot hr i j x S k v B hv he)) : partWeight hr i j x S k v p = 0 := by
  obtain ⟨l,m⟩ := p
  apply (refineSlice hr i j x l S k).amount_zero
  rintro ⟨y,hy,hy'⟩
  obtain ⟨ha,⟨_,hq⟩,_⟩ := (((refineSlice hr i j x l S k).valid m).2 y hy).2.2
  rw [hy'] at hq
  let t : Located hr i j x B := ⟨⟨(l,y),ha⟩,he.trans hq⟩
  have h := (slot_exists hr i j x S k v B hv he t).choose_spec.2 m ⟨hy,hy'⟩
  exact hp ⟨t,Prod.ext rfl h.symm⟩

include hv he in
theorem hasSum_part (hx : (Dst).realWeight x ≠ 0) :
    HasSum (partWeight hr i j x S k v) (∑ᶠ t, sliceWeight hr i j x B t) := by
  classical
  let _ := located_finite hr i j x B hx
  let _ := Fintype.ofFinite (Located hr i j x B)
  apply ((slot_injective hr i j x S k v B hv he).hasSum_iff
    (occupied hr i j x S k v B hv he)).mp
  rw [finsum_eq_sum_of_fintype]
  have he' : partWeight hr i j x S k v ∘ slot hr i j x S k v B hv he =
      sliceWeight hr i j x B := funext (slot_amount hr i j x S k v B hv he)
  rw [he']
  exact hasSum_fintype _
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
