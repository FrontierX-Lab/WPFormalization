import Papers.WP.Proof.Geometry.ActualCuspCenterTransition.Germ
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspCenterTransition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.CuspDepthTransition WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Actual holomorphic compatibility with the original class center is a
UNIT ROTATION, derived by Mathlib's equality case of Schwarz's lemma.
Neither a C0 homeomorphism nor modulus preservation is called analytic. -/
theorem actual_unit_rotation (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4):
    ∃c:ℂ,‖c‖=1 ∧ ∀z:ℂ,‖z‖<cuspDiskRadius e→
      complexTransition C j e he hes z=z*c:=by
  let F:=complexTransition C j e he hes
  let r:=cuspDiskRadius e
  have hr:0<r:=cuspDiskRadius_pos e
  have hzero:F 0=0:=complexTransition_zero C j e he hes
  have hd:DifferentiableOn ℂ F (Metric.ball 0 r):=by
    intro z hz
    have hz':‖z‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
    by_cases h0:z=0
    · subst z
      exact (complexTransition_analyticAt_zero C j e he hes).differentiableAt.differentiableWithinAt
    · exact (complexTransition_analyticAt_puncture C j e he hes ⟨z,h0,hz'⟩).differentiableAt.differentiableWithinAt
  have hmaps:MapsTo F (Metric.ball 0 r) (Metric.closedBall (F 0) r):=by
    intro z hz
    have hz':‖z‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
    change dist (F z) (F 0)≤r
    rw [hzero,dist_zero_right,complexTransition_norm C j e he hes z hz']
    exact hz'.le
  let z0:ℂ:=(r/2:ℝ)
  have hz0:z0≠0:=Complex.ofReal_ne_zero.mpr (by positivity)
  have hz0norm:‖z0‖<r:=by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  have hslope:‖dslope F 0 z0‖=r/r:=by
    rw [dslope_of_ne F hz0,slope_def_module,hzero,sub_zero,sub_zero,norm_smul,norm_inv,
      complexTransition_norm C j e he hes z0 hz0norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0),
      div_self hr.ne']
  obtain ⟨c,hc,hformula⟩:=Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hd hmaps
    ⟨z0,by simpa only [Metric.mem_ball,dist_zero_right] using hz0norm,hslope⟩
  refine ⟨c,?_,?_⟩
  · simpa only [div_self hr.ne'] using hc
  · intro z hz
    have hh:=hformula (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
    simpa only [hzero,sub_zero,zero_add,smul_eq_mul] using hh

theorem actual_transition_unit_rotation (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4):
    ∃c:ℂ,‖c‖=1 ∧ ∀w:PuncturedDisk (cuspDiskRadius e),
      (sourceClassTransition C j e he hes w).val=w.val*c:=by
  obtain ⟨c,hc,heq⟩:=actual_unit_rotation C j e he hes
  exact ⟨c,hc,fun w=>(complexTransition_of_mem C j e he hes w.val w.property).symm.trans
    (heq w.val w.property.2)⟩

end WP.V5.Spectral.CuspCenterTransition
