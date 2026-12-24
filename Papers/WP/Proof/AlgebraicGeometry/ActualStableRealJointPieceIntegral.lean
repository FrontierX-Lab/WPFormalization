import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPieceDensity

/-! Each disk term is integrable and its integral can be computed on the source piece. -/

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

theorem output_integrable : Integrable (T.output m β) := by
  obtain ⟨C,hC⟩ := (Src).compact.exists_bound_of_continuousOn (Src).smooth.continuous.continuousOn
  have h : ∀ v : RealModel 1, ‖T.amount m v‖ ≤ |C| := by
    intro v
    by_cases hv : v ∈ T.read m '' T.piece m
    · obtain ⟨t,ht,rfl⟩ := hv
      obtain ⟨ha,_⟩ := ((T.valid m).2 t ht).2.2
      rw [T.amount_at m ht]
      exact (hC _ ((Src).supportReal ((A).positive_source ha))).trans (le_abs_self _)
    rw [T.amount_zero m hv,norm_zero]
    exact abs_nonneg _
  exact ((P₀).integrable_realRead β k).bdd_mul (T.amount_measurable m).aestronglyMeasurable
    (Filter.Eventually.of_forall h)

theorem portion_integrable : IntegrableOn (portionDensity hr i j x l S k β) (T.piece m) := by
  have hi := (T.output_integrable m β).integrableOn (s := T.read m '' T.piece m)
  refine ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (T.measurable m)
    (T.has_deriv m) (T.valid m).1 (T.output m β)).mp hi).congr ?_
  filter_upwards [ae_restrict_mem (T.measurable m)] with w hw
  exact T.transform m β hw

theorem portion_integral :
    (∫ w in T.piece m, portionDensity hr i j x l S k β w) = ∫ v, T.output m β v := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => T.output_zero m β),
    integral_image_eq_integral_abs_det_fderiv_smul volume (T.measurable m)
      (T.has_deriv m) (T.valid m).1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (T.measurable m)] with w hw
  exact (T.transform m β hw).symm

end Refinement
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
