import Papers.WP.Proof.Spectral.V5ActualLaplacian

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalTrials
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem zeroExtendedLift_zero : ActualPDE.zeroExtendedLift Γ 0 = 0 := by
  funext z
  by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift,hz]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem zeroExtendedLift_add (u v : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (u+v) = ActualPDE.zeroExtendedLift Γ u + ActualPDE.zeroExtendedLift Γ v := by
  funext z
  by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift,hz]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem zeroExtendedLift_smul (c : ℂ) (u : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (c • u) = c • ActualPDE.zeroExtendedLift Γ u := by
  funext z
  by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift,hz]

theorem smoothSquareIntegrable_zero : ActualPDE.IsSmoothSquareIntegrable Γ 0 := by
  refine ⟨?_,MemLp.zero⟩
  rw [zeroExtendedLift_zero Γ]
  exact contDiffOn_const

theorem smoothSquareIntegrable_add (u v : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v) :
    ActualPDE.IsSmoothSquareIntegrable Γ (u+v) := by
  refine ⟨?_,hu.2.add hv.2⟩
  rw [zeroExtendedLift_add Γ]
  exact hu.1.add hv.1

theorem smoothSquareIntegrable_smul (c : ℂ) (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    ActualPDE.IsSmoothSquareIntegrable Γ (c • u) := by
  refine ⟨?_,hu.2.const_smul c⟩
  rw [zeroExtendedLift_smul Γ]
  exact hu.1.const_smul c

theorem smooth_lift_contDiffAt_two (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (z : ℍ) :
    ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) := by
  have ho : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  exact ((hu.1 (z : ℂ) z.im_pos).contDiffAt (ho.mem_nhds z.im_pos)).of_le (by simp)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem positiveHyperbolicExpression_zero (z : ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ 0 z = 0 := by
  unfold ActualPDE.positiveHyperbolicExpression
  rw [zeroExtendedLift_zero]
  have he : Laplacian.laplacian (0 : ℂ → ℂ) = 0 :=
    InnerProductSpace.laplacian_const (E := ℂ) (c := (0 : ℂ))
  rw [he]
  simp

theorem positiveHyperbolicExpression_add (u v : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v) (z : ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ (u+v) z =
      ActualPDE.positiveHyperbolicExpression Γ u z + ActualPDE.positiveHyperbolicExpression Γ v z := by
  unfold ActualPDE.positiveHyperbolicExpression
  rw [zeroExtendedLift_add Γ,(smooth_lift_contDiffAt_two Γ u hu z).laplacian_add
    (smooth_lift_contDiffAt_two Γ v hv z)]
  exact mul_add _ _ _

theorem positiveHyperbolicExpression_smul (c : ℂ) (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (z : ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ (c • u) z = c • ActualPDE.positiveHyperbolicExpression Γ u z := by
  unfold ActualPDE.positiveHyperbolicExpression
  rw [zeroExtendedLift_smul Γ,InnerProductSpace.laplacian_smul c (smooth_lift_contDiffAt_two Γ u hu z)]
  simp only [smul_eq_mul]
  ring

end WP.V5.Stage1.CriticalTrials
