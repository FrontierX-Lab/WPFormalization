import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Targets
import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.Tangencies

/-! Only definitional SAME-object transport and the already proved actual
reflection group identity. None of the three prior targets is inhabited. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.SchulzeExact
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped MatrixGroups UpperHalfPlane NNReal

theorem positive_group_eq (s : Waist) :
    sourceGroup ⟨s.val, s.property.le⟩ = actualFunnelGroup s := rfl

theorem endpoint_group_eq : sourceGroup 0 = twoParabolicSLGroup 2 := by
  norm_num [sourceGroup]

theorem positive_Euler_eq (s : Waist) (z : ℂ) :
    actualEulerProduct ⟨s.val, s.property.le⟩ z = ModelZeta.actualEulerProduct s z := rfl

private theorem source_edge_nonzero (s : ℝ≥0) (hs : s ≠ 0) (z : ℂ) :
    sourceEdgeFactor s z = ModelZeta.waistFactor s.val z := by
  unfold sourceEdgeFactor
  exact ite_eq_right hs

theorem positive_edge_eq (s : Waist) (z : ℂ) :
    sourceEdgeFactor ⟨s.val, s.property.le⟩ z = ModelZeta.waistFactor s.val z := by
  have hn : (⟨s.val, s.property.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hh := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    change s.val = 0 at hh
    exact s.property.ne' hh
  exact source_edge_nonzero ⟨s.val, s.property.le⟩ hn z


theorem endpoint_edge_eq (z : ℂ) : sourceEdgeFactor 0 z = 1 := by
  simp [sourceEdgeFactor]

theorem exact_actual_reflection_group (s : ℝ≥0) :
    ((sourceGroup s).map (MulAut.conj (SchulzeReflection.scaling s.val)).toMonoidHom).map
      Matrix.SpecialLinearGroup.toGL = SchulzeReflection.sourceGroup s.val :=
  SchulzeReflection.actual_group_eq_source s.val

theorem positiveFamily (F : NormalSourceFamily) : ActualFunnelFamily where
  discrete s := F.discrete ⟨s.val, s.property.le⟩
  free s := F.free ⟨s.val, s.property.le⟩
  graph s := F.graph ⟨s.val, s.property.le⟩

end WP.V5.Spectral.SchulzeExact
