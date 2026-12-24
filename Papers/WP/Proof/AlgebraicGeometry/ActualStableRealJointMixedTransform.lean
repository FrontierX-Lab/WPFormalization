import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedRead

/-! Change of variables for the mixed coefficient on a single disk piece. -/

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


variable {S : Forget.Fibre.System (forget hr) (targetCurve hr j x)} (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]


variable (v : RealModel 1)
variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
local notation "R₁" => refineSlice hr i j x l S k


namespace Mixed

variable {β : (realDiagram (arrows hr)).forms 4} {a b : Fin (2 * WP.dimension g n)}

local notation "f₀" => sheet (regular hr) D₀ U₀ V₀ β i j x a b l

namespace Reading

variable (H : Reading hr j x S β a b)

local notation "T" => refineSlice hr i j x l S k


def density (v : RealModel 1) := S.cover.weight k k (axisR v) * H.value k v

variable (m : ℕ)

def output (v : RealModel 1) := (T).amount m v * H.density k v

theorem output_zero (hv : w ∉ (T).read m '' (T).piece m) :
    H.output i l k m w = 0 := by
  rw [output,(T).amount_zero m hv,zero_mul]

theorem transform (hw : w ∈ (T).piece m) :
    |(fderiv ℝ ((T).read m) w).det| • H.output i l k m ((T).read m w) =
      portion hr i j x l S k β a b w := by
  obtain ⟨_,hn,ha,⟨hv,he⟩,_⟩ := ((T).valid m).2 w hw
  rw [abs_of_nonneg hn,smul_eq_mul,output,(T).amount_at m hw,portion,dite_eq_left ha,
    ← he,S.portion_at k hv,H.change i l k m w hw,density]
  ring

theorem transform_norm (hw : w ∈ (T).piece m) :
    |(fderiv ℝ ((T).read m) w).det| • ‖H.output i l k m ((T).read m w)‖ =
      ‖portion hr i j x l S k β a b w‖ := by
  rw [← H.transform i l k m hw,norm_smul,smul_eq_mul]
  simp only [Real.norm_eq_abs,abs_abs]

theorem output_norm (v : RealModel 1) :
    ‖H.output i l k m v‖ = (T).amount m v * ‖H.density k v‖ := by
  rw [output,norm_mul,Real.norm_eq_abs,abs_of_nonneg ((T).amount_nonneg m v)]

end Reading

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
