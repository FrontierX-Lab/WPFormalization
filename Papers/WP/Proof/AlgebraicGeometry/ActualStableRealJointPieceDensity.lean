import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPortionDensity

/-! The signed and absolute density transformations on each measurable piece. -/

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

namespace Refinement

variable {hr i j x l S k} (T : Refinement hr i j x l S k) (m : ℕ)

variable (β : (realDiagram (arrows hr)).forms 2)

def output (v : RealModel 1) := T.amount m v * (P₀).realRead β k v

theorem output_zero (hv : w ∉ T.read m '' T.piece m) : T.output m β w = 0 := by
  rw [output,T.amount_zero m hv,zero_mul]

theorem transform (hw : w ∈ T.piece m) :
    |(fderiv ℝ (T.read m) w).det| • T.output m β (T.read m w) =
      portionDensity hr i j x l S k β w := by
  obtain ⟨_,hn,ha,⟨hv,he⟩,hp⟩ := (T.valid m).2 w hw
  rw [abs_of_nonneg hn,smul_eq_mul,output,T.amount_at m hw,portionDensity,dite_eq_left ha,
    ← he,S.portion_at k hv,Blocks.integrand,Set.indicator_of_mem ha,hp β]
  unfold Moving.FibreIntegral.Plane.Parametrization.realRead
  ring

theorem transform_norm (hw : w ∈ T.piece m) :
    |(fderiv ℝ (T.read m) w).det| • ‖T.output m β (T.read m w)‖ =
      ‖portionDensity hr i j x l S k β w‖ := by
  rw [← T.transform m β hw,norm_smul,smul_eq_mul]
  simp only [Real.norm_eq_abs,abs_abs]

end Refinement
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
