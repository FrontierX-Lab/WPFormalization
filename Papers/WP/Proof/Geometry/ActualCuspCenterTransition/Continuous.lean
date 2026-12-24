import Papers.WP.Proof.Geometry.ActualCuspDepthTransition.Transition
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
namespace WP.V5.Spectral.CuspCenterTransition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.CuspDepthTransition WP.V5.Task2.CriticalMoving Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- The genuine actual source/class transition, extended by the SAME
filled center value zero. It creates no new filled space or complex atlas. -/
def complexTransition (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4) (z:ℂ):ℂ:=
  if hz:z≠0 ∧ ‖z‖<cuspDiskRadius e then
    (sourceClassTransition C j e he hes ⟨z,hz⟩).val else 0

lemma complexTransition_of_mem (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (z:ℂ) (hz:z≠0 ∧ ‖z‖<cuspDiskRadius e):
    complexTransition C j e he hes z=(sourceClassTransition C j e he hes ⟨z,hz⟩).val:=by
  rw [complexTransition,dite_eq_left hz]

lemma complexTransition_zero (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4):
    complexTransition C j e he hes 0=0:=by simp [complexTransition]

/-- The exact modulus statement includes the filled center, derived from
all original geometric cutoffs rather than a chosen chart convention. -/
lemma complexTransition_norm (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (z:ℂ) (hz:‖z‖<cuspDiskRadius e):
    ‖complexTransition C j e he hes z‖=‖z‖:=by
  by_cases h0:z=0
  · rw [h0,complexTransition_zero]
  · rw [complexTransition_of_mem C j e he hes z ⟨h0,hz⟩,
      sourceClassTransition_norm]

/-- Continuity at the genuine center follows from the ACTUAL norm
identity; analyticity is a separate subsequent proof. -/
theorem complexTransition_continuousAt_zero (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hes:e≤1/4):ContinuousAt (complexTransition C j e he hes) 0:=by
  apply Metric.continuousAt_iff.mpr
  intro eps heps
  refine ⟨min eps (cuspDiskRadius e),lt_min heps (cuspDiskRadius_pos e),?_⟩
  intro z hz
  have hz' : ‖z‖ < min eps (cuspDiskRadius e) := by
    simpa only [dist_zero_right] using hz
  rw [complexTransition_zero,dist_zero_right,
    complexTransition_norm C j e he hes z (hz'.trans_le (min_le_right _ _))]
  exact hz'.trans_le (min_le_left _ _)

theorem complexTransition_continuousAt_puncture (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hes:e≤1/4) (z:ℂ) (hz:z≠0 ∧ ‖z‖<cuspDiskRadius e):
    ContinuousAt (complexTransition C j e he hes) z:=by
  have hD:IsOpen {w:ℂ|w≠0 ∧ ‖w‖<cuspDiskRadius e}:=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hf:Continuous (fun w:PuncturedDisk (cuspDiskRadius e)=>
      complexTransition C j e he hes w.val):=by
    have hfun:(fun w:PuncturedDisk (cuspDiskRadius e)=>complexTransition C j e he hes w.val)=
        (fun w=>(sourceClassTransition C j e he hes w).val):=by
      funext w
      exact complexTransition_of_mem C j e he hes w.val w.property
    rw [hfun]
    exact continuous_subtype_val.comp (sourceClassTransition C j e he hes).continuous
  have hC:ContinuousOn (complexTransition C j e he hes)
      {w:ℂ|w≠0 ∧ ‖w‖<cuspDiskRadius e}:=
    continuousOn_iff_continuous_domRestrict.mpr hf
  exact hC.continuousAt (hD.mem_nhds hz)

end WP.V5.Spectral.CuspCenterTransition
