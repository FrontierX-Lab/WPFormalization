import Papers.WP.Proof.Geometry.ActualCuspDepthTransition.Depth
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Labels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspDepthTransition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

lemma source_class_disk_range (j:Fin C.atlas.count) (e:ℝ) (he:0<e):
    range (cuspDiskInclusion C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
      (generator_signed_frame C j) one_ne_zero e he)=
    range (classDiskMap C.lift.group e he (sourceCuspEquiv C j)):=by
  rw [range_cuspDiskInclusion,range_classDiskMap,sourceCuspEquiv_region]

/-- A genuine transition between the original positive signed source
chart and the SOLE original cusp-class chart, on the SAME surface/cut.
Both embeddings and their complete identical ranges are proved above. -/
def sourceClassTransition (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4):
    PuncturedDisk (cuspDiskRadius e)≃ₜPuncturedDisk (cuspDiskRadius e):=
  let hS:=cuspDiskInclusion_isOpenEmbedding C.lift.group (C.atlas.generator j)
    (generator_primitive C j).1 (generator_abs_trace C j) (generator_primitive C j).2
    (C.atlas.scaling j) 1 (generator_signed_frame C j) one_ne_zero e he hes
  let hT:=classDiskMap_isOpenEmbedding C.lift.group e he hes (sourceCuspEquiv C j)
  hS.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr (source_class_disk_range C j e he)).trans hT.isEmbedding.toHomeomorph.symm)

/-- Whole actual point equality, not only equality of genus or cusp label. -/
theorem sourceClassTransition_point (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (w:PuncturedDisk (cuspDiskRadius e)):
    classDiskMap C.lift.group e he (sourceCuspEquiv C j) (sourceClassTransition C j e he hes w)=
      cuspDiskInclusion C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
        (generator_signed_frame C j) one_ne_zero e he w:=by
  let hT:=classDiskMap_isOpenEmbedding C.lift.group e he hes (sourceCuspEquiv C j)
  change (hT.isEmbedding.toHomeomorph (sourceClassTransition C j e he hes w)).val=_
  unfold sourceClassTransition
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  rfl

/-- EVERY smaller geometric displacement cutoff is preserved by the
actual source/class transition. No modulus compatibility field is assumed. -/
theorem sourceClassTransition_depth (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (d:ℝ) (hd:0<d) (hde:d<e) (w:PuncturedDisk (cuspDiskRadius e)):
    ‖(sourceClassTransition C j e he hes w).val‖<cuspDiskRadius d↔
      ‖w.val‖<cuspDiskRadius d:=by
  let c:=sourceCuspEquiv C j
  have hsrc:=cuspDiskInclusion_mem_depth_iff C.lift.group (C.atlas.generator j)
    (generator_primitive C j).1 (generator_abs_trace C j) (generator_primitive C j).2
    (C.atlas.scaling j) 1 (generator_signed_frame C j) one_ne_zero e he hes d hd hde w
  have htar:=cuspDiskInclusion_mem_depth_iff C.lift.group (cuspClassPrimitive C.lift.group c).val
    (cuspClassPrimitive C.lift.group c).property.1
    (cuspClassPrimitive C.lift.group c).property.2.1
    (cuspClassPrimitive C.lift.group c).property.2.2
    (cuspClassFrame C.lift.group c) (cuspClassShift C.lift.group c)
    (cuspClassFrame_form C.lift.group c) (cuspClassShift_ne_zero C.lift.group c)
    e he hes d hd hde (sourceClassTransition C j e he hes w)
  change classDiskMap C.lift.group e he c (sourceClassTransition C j e he hes w)∈
    cuspRegion C.lift.group d (cuspClassPrimitive C.lift.group c).val↔_ at htar
  rw [←cuspClassRegionAt_representative C.lift.group d c] at htar
  change classDiskMap C.lift.group e he (sourceCuspEquiv C j)
      (sourceClassTransition C j e he hes w)∈
      cuspClassRegionAt C.lift.group d (sourceCuspEquiv C j)↔_ at htar
  rw [sourceClassTransition_point,sourceCuspEquiv_region] at htar
  exact htar.symm.trans hsrc

/-- The original unnormalised q-radius is exactly preserved. This is
deduced from ALL true smaller cutoffs and their exact physical range. -/
theorem sourceClassTransition_norm (j:Fin C.atlas.count) (e:ℝ) (he:0<e) (hes:e≤1/4)
    (w:PuncturedDisk (cuspDiskRadius e)):
    ‖(sourceClassTransition C j e he hes w).val‖=‖w.val‖:=by
  let a:=‖(sourceClassTransition C j e he hes w).val‖
  let b:=‖w.val‖
  have ha:a<cuspDiskRadius e:=(sourceClassTransition C j e he hes w).property.2
  have hb:b<cuspDiskRadius e:=w.property.2
  have hr:0<(a+b)/2:=by
    have hb0:0<b:=norm_pos_iff.mpr w.property.1
    have ha0:0≤a:=norm_nonneg _
    linarith
  obtain ⟨d,hd,hde,hdr⟩:=exists_smaller_depth_of_radius e ((a+b)/2) he hr (by linarith)
  have hiff:=sourceClassTransition_depth C j e he hes d hd hde w
  change a<cuspDiskRadius d↔b<cuspDiskRadius d at hiff
  rw [hdr] at hiff
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh:=hiff.mp (by linarith)
    linarith
  · have hh:=hiff.mpr (by linarith)
    linarith

end WP.V5.Spectral.CuspDepthTransition
