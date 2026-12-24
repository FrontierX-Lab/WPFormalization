import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedTransform

/-! Integrability and absolute change of variables on each measurable piece. -/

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


variable (m : ℕ)

theorem output_integrable : Integrable (H.output i l k m) := by
  obtain ⟨C,hC⟩ := (Src).compact.exists_bound_of_continuousOn (Src).smooth.continuous.continuousOn
  have h : ∀ v : RealModel 1, ‖(T).amount m v‖ ≤ |C| := by
    intro v
    by_cases hv : v ∈ (T).read m '' (T).piece m
    · obtain ⟨t,ht,rfl⟩ := hv
      obtain ⟨ha,_⟩ := (((T).valid m).2 t ht).2.2
      rw [(T).amount_at m ht]
      exact (hC _ ((Src).supportReal ((A).positive_source ha))).trans (le_abs_self _)
    rw [(T).amount_zero m hv,norm_zero]
    exact abs_nonneg _
  exact (H.finite k).bdd_mul ((T).amount_measurable m).aestronglyMeasurable
    (Filter.Eventually.of_forall h)

include H in
theorem on_piece : IntegrableOn (portion hr i j x l S k β a b) ((T).piece m) := by
  have hi := (H.output_integrable i l k m).integrableOn (s := (T).read m '' (T).piece m)
  refine ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    ((T).measurable m)
    ((T).has_deriv m) ((T).valid m).1 (H.output i l k m)).mp hi).congr ?_
  filter_upwards [ae_restrict_mem ((T).measurable m)] with w hw
  exact H.transform i l k m hw

theorem portion_integral :
    (∫ w in (T).piece m, portion hr i j x l S k β a b w) = ∫ v, H.output i l k m v := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => H.output_zero i l k m),
    integral_image_eq_integral_abs_det_fderiv_smul volume ((T).measurable m)
      ((T).has_deriv m) ((T).valid m).1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((T).measurable m)] with w hw
  exact (H.transform i l k m hw).symm

theorem portion_absolute :
    (∫ w in (T).piece m, ‖portion hr i j x l S k β a b w‖) = ∫ v, ‖H.output i l k m v‖ := by
  have hz : ∀ v ∉ (T).read m '' (T).piece m, ‖H.output i l k m v‖ = 0 := by
    intro v hv
    rw [H.output_zero i l k m hv,norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_image_eq_integral_abs_det_fderiv_smul volume ((T).measurable m)
      ((T).has_deriv m) ((T).valid m).1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((T).measurable m)] with w hw
  exact (H.transform_norm i l k m hw).symm

end Reading

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
