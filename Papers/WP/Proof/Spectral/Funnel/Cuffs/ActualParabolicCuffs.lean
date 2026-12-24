import Papers.WP.Proof.Spectral.Funnel.Cuffs.ActualCuffPrimitivity
import Papers.WP.Proof.Local.WeilPetersson.PeripheralData

/-! The two actual primitive source generators are genuine noncentral
parabolics. This does not assert they enumerate all cusp classes yet. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelCuffProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

theorem actual_A_parabolic (w : ℝ) (hw : 0 < w) :
    IsParabolicPSL (QuotientGroup.mk (parabolicA w):PSL2) := by
  apply isParabolicPSL_mk
  apply (Matrix.isParabolic_iff_of_upperTriangular (by rfl)).mpr
  exact ⟨rfl,ne_of_gt hw⟩

theorem actual_B_parabolic (w : ℝ) (hw : 0 < w) :
    IsParabolicPSL (QuotientGroup.mk (parabolicB w):PSL2) := by
  apply isParabolicPSL_mk
  constructor
  · rintro ⟨c,hc⟩
    have h:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ=>M 1 0) hc
    simp only [Matrix.scalar_apply] at h
    change 0= -w at h
    linarith
  · unfold parabolicB
    norm_num [Matrix.discr_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two]

/-- Actual noncentral parabolic AND actual ambient primitivity, on the
same source group. No numerical cusp label replaces either condition. -/
theorem actual_two_primitive_parabolics (w : ℝ) (hw : 2 < w) :
    IsParabolicPSL (QuotientGroup.mk (parabolicA w):PSL2) ∧
      IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
        (QuotientGroup.mk (parabolicA w):PSL2) ∧
    IsParabolicPSL (QuotientGroup.mk (parabolicB w):PSL2) ∧
      IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
        (QuotientGroup.mk (parabolicB w):PSL2) :=
  ⟨actual_A_parabolic w (by linarith),actual_A_primitive w hw,
    actual_B_parabolic w (by linarith),actual_B_primitive w hw⟩

end WP.V5.Spectral.FunnelCuffProof
