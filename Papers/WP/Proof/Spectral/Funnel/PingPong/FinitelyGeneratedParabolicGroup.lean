import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! Actual finite generation and noncyclicity, usable by the generic true
Nielsen-core geometry. No finite-area/end/classification result is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open Set WP.V5.Local WP.V5.Local.Representation
open scoped UpperHalfPlane MatrixGroups IsMulCommutative

lemma free_bool_generators_not_commute :
    FreeGroup.of true*FreeGroup.of false ≠
      FreeGroup.of false*FreeGroup.of true := by
  intro he
  have h:=congrArg FreeGroup.toWord he
  norm_num [FreeGroup.toWord_mul,FreeGroup.toWord_of,FreeGroup.reduce] at h

theorem parabolicSurfaceGroup_fg (w : ℝ) (hw : 2 < w) :
    (parabolicSurfaceGroup w hw).val.group.FG := by
  change (sourcePSLHom w).range.FG
  exact (Group.fg_iff_subgroup_fg _).mp inferInstance

theorem parabolicSurfaceGroup_noncyclic (w : ℝ) (hw : 2 < w) :
    ¬IsCyclic (parabolicSurfaceGroup w hw).val.group := by
  intro hc
  let _ : IsCyclic (sourcePSLHom w).range := hc
  let e := MonoidHom.ofInjective (sourcePSLHom_injective w hw)
  let _ : IsCyclic (FreeGroup Bool) := isCyclic_of_injective e.toMonoidHom e.injective
  exact free_bool_generators_not_commute (mul_comm _ _)

theorem sourceParabolicAtWaist_fg (s : ℝ) (hs : 0 < s) :
    (sourceParabolicAtWaist s hs).val.group.FG :=
  parabolicSurfaceGroup_fg _ (source_waist_parameter_gt_two s hs)

theorem sourceParabolicAtWaist_noncyclic (s : ℝ) (hs : 0 < s) :
    ¬IsCyclic (sourceParabolicAtWaist s hs).val.group :=
  parabolicSurfaceGroup_noncyclic _ (source_waist_parameter_gt_two s hs)

end WP.V5.Spectral.FunnelPingPongProof
