import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSheetAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiskSystem

/-! Reassemble the countable disjoint pieces on the real parameter plane. -/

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

variable (β : (realDiagram (arrows hr)).forms 2)

local notation "Dens" => Moving.FibreIntegral.Plane.Parametrization.realRead P₀ β k

theorem share_total (hx : (Dst).realWeight x ≠ 0) :
    (∑ a, ∫ y, chartShare hr a j x S k y * Dens y) = ∫ y, Dens y := by
  rw [← integral_finsetSum _ (fun a _ => share_integrable hr a j x S k β hx)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  by_cases hz : Dens y = 0
  · rw [hz,mul_zero]
  have hw : S.weight k k (axisR y) ≠ 0 := left_ne_zero_of_mul hz
  rw [disk_unity hr j x S k y hx
    (S.weight_inner k (subset_tsupport (S.weight k k) hw)),one_mul]

theorem disk_read (hx : (Dst).realWeight x ≠ 0) :
    cutRead hr β j x = (P₀).integral β := by
  rw [cutRead_eq hr j x β fun a => assemble_absolute hr a j x S β hx]
  simp_rw [fun a => assemble_read hr a j x S β hx]
  rw [Finset.sum_comm]
  simp_rw [fun d => share_total hr j x S d β hx]
  exact (P₀).integral_realRead β

theorem exceptional_smooth (t : Fin n) :
    onSmooth hr (E₀ t).curvature 1 := by
  intro a y u hp hh
  let _ : Smooth (targetCurve hr a y).prestable.projection := hh
  obtain ⟨M⟩ := disk_system hr (targetCurve hr a y)
  rw [disk_read hr a y M _ hp.ne']
  obtain ⟨d,hw,ha,hz,hd,hn⟩ := M.simple S₀ D₀ (atlas hr) (atlas hr₁) t
  exact plane_degree hr (M.charts S₀) t d hw ha hz hd hn

theorem exceptional_degree (t : Fin n) : HasDegree T₀ U₀ V₀ (E₀ t) 1 :=
  degree_on_smooth hr (E₀ t) 1 (exceptional_smooth hr t)
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
