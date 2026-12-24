import Papers.WP.Proof.Geometry.ActualCuspCenterTransition.Rotation
import Papers.WP.Proof.Geometry.ActualCuspDisk.Planar
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.OpenCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspCenterTransition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspDepthTransition
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- A genuine complex unit rotation preserves the complete explicit
smooth metric factor, including the exact flat filled-center value. -/
lemma diskFactor_unit_rotation (b:ℝ) (c:ℂ) (hc:‖c‖=1) (z:ℂ):
    diskFactor b (z*c)=diskFactor b z:=by
  have hc0:c≠0:=by
    intro h
    rw [h,norm_zero] at hc
    norm_num at hc
  unfold diskFactor diskHeight
  simp only [mul_eq_zero,hc0,or_false,norm_mul,hc,mul_one]

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Every actual positive source q-point agrees with the ORIGINAL sole
filled class chart after a proved complex unit rotation. The proof uses
actual analytic germs, removability and Schwarz, not an assumed chart
compatibility or a second filled analytic structure. -/
theorem actual_source_filled_center_graph (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hefill:e≤fillCut):
    ∃c:ℂ,‖c‖=1 ∧ ∀w:PuncturedDisk (cuspDiskRadius e),
      ∃v:FillDisk,v.val=w.val*c ∧
      oldPoint C.lift.group (cuspDiskInclusion C.lift.group (C.atlas.generator j)
        (C.atlas.scaling j) 1 (generator_signed_frame C j) one_ne_zero e he w)=
        centerChart C.lift.group (sourceCuspEquiv C j) v:=by
  have hes:e≤1/4:=hefill.trans (by norm_num [fillCut])
  obtain ⟨c,hc,hrotation⟩:=actual_transition_unit_rotation C j e he hes
  have hc0:c≠0:=by
    intro h
    rw [h,norm_zero] at hc
    norm_num at hc
  have hrad:cuspDiskRadius e≤fillRadius:=by
    by_cases h:e=fillCut
    · rw [h]
    · exact (cuspDiskRadius_strictMono he (lt_of_le_of_ne hefill h)).le
  refine ⟨c,hc,?_⟩
  intro w
  have hw0:w.val*c≠0:=mul_ne_zero w.property.1 hc0
  have hnorm:‖w.val*c‖<cuspDiskRadius e:=by
    rw [norm_mul,hc,mul_one]
    exact w.property.2
  let we:PuncturedDisk (cuspDiskRadius e):=⟨w.val*c,hw0,hnorm⟩
  let wf:PuncturedDisk fillRadius:=⟨w.val*c,hw0,hnorm.trans_le hrad⟩
  refine ⟨punctureInclusion wf,rfl,?_⟩
  have hT:sourceClassTransition C j e he hes w=we:=by
    apply Subtype.ext
    exact hrotation w
  have hpoint:=sourceClassTransition_point C j e he hes w
  rw [hT] at hpoint
  calc
    _=oldPoint C.lift.group (classDiskMap C.lift.group e he (sourceCuspEquiv C j) we):=
      congrArg (oldPoint C.lift.group) hpoint.symm
    _=oldPoint C.lift.group
        (classDiskMap C.lift.group fillCut fillCut_pos (sourceCuspEquiv C j) wf):=
      congrArg (oldPoint C.lift.group)
        (classDiskMap_depth_compatible C.lift.group e fillCut he fillCut_pos
          (sourceCuspEquiv C j) (w.val*c) we.property wf.property)
    _=centerChart C.lift.group (sourceCuspEquiv C j) (punctureInclusion wf):=
      (centerChart_puncture C.lift.group (sourceCuspEquiv C j) wf).symm

end WP.V5.Spectral.CuspCenterTransition
