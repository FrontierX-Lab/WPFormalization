import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlotSum

/-! The transported weights sum to one over every point in the smaller disk. -/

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

theorem outside (hv : axisR v ∉ ball 0 (K₀).small.r) (p : (A).Item × ℕ) :
    partWeight hr i j x S k v p = 0 := by
  obtain ⟨l,m⟩ := p
  let R := refineSlice hr i j x l S k
  apply R.amount_zero
  rintro ⟨y,hy,rfl⟩
  obtain ⟨_,h,_⟩ := ((R.valid m).2 y hy).2.2
  exact hv h.1

def chartShare := ∑' p, partWeight hr i j x S k v p

theorem chartShare_nonneg : 0 ≤ chartShare hr i j x S k v :=
  tsum_nonneg (part_nonneg hr i j x S k v)

theorem summable_part (hx : (Dst).realWeight x ≠ 0) :
    Summable (partWeight hr i j x S k v) := by
  by_cases hv : axisR v ∈ ball 0 (K₀).small.r
  · obtain ⟨b,hb⟩ := reaches hr j x S k v hv
    exact (hasSum_part hr i j x S k v b hv hb hx).summable
  simp only [show partWeight hr i j x S k v = 0 from funext (outside hr i j x S k v hv)]
  exact summable_zero

theorem disk_unity (hx : (Dst).realWeight x ≠ 0)
    (hv : axisR v ∈ ball 0 (K₀).small.r) :
    ∑ a, chartShare hr a j x S k v = 1 := by
  obtain ⟨b,hb⟩ := reaches hr j x S k v hv
  exact (Finset.sum_congr rfl (fun a _ =>
    (hasSum_part hr a j x S k v b hv hb hx).tsum_eq)).trans (located_unity hr j x b hx)

theorem chartShare_le (hx : (Dst).realWeight x ≠ 0) :
    chartShare hr i j x S k v ≤ 1 := by
  by_cases hv : axisR v ∈ ball 0 (K₀).small.r
  · rw [← disk_unity hr j x S k v hx hv]
    exact Finset.single_le_sum (f := fun a => chartShare hr a j x S k v)
      (fun a _ => chartShare_nonneg hr a j x S k v) (Finset.mem_univ i)
  simp [chartShare,outside hr i j x S k v hv]
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
