import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries

/-! Genuine consumption of the approved fixed-operator form dictionary, using
the proved weak-gradient producer and uniqueness. The original actual smooth
square-integrable quotient function supplies the inputs; no energy identity is
a normal premise or a new result field. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_C1_plane_weak_gradient (u : ActualPDE.Surface Γ → ℂ)
    (hC1 : ContDiffOn ℝ 1 (planeLift Γ u) upperPlane) :
    IsWeakGradient Γ u (fun p => fderiv ℝ (planeLift Γ u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Γ u) p (0, 1)) :=
  weakGradientOn_of_C1 (isOpen_lt continuous_const continuous_snd) _ hC1

theorem actual_smooth_plane_C1 (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    ContDiffOn ℝ 1 (planeLift Γ u) upperPlane := by
  have heq : planeLift Γ u = ActualPDE.zeroExtendedLift Γ u ∘ Complex.equivRealProdCLM.symm := rfl
  rw [heq]
  exact (hu.1.of_le (by simp)).comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn
    (fun _ hp => hp)

theorem actual_smooth_weakEnergy_eq_gradient (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    weakEnergy Γ u = gradientEnergy Γ
      (fun p => fderiv ℝ (planeLift Γ u) p (1, 0))
      (fun p => fderiv ℝ (planeLift Γ u) p (0, 1)) :=
  weakEnergy_eq_gradientEnergy Γ (actual_C1_plane_weak_gradient Γ u
    (actual_smooth_plane_C1 Γ u hu))

/-- The fixed original closed differential graph and its actual L2 representative,
not an arbitrary quadratic form or a chosen operator admitted in a head type. -/
theorem actual_smooth_closed_form_energy
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (hu.2.toLp u) =
      gradientEnergy Γ (fun p => fderiv ℝ (planeLift Γ u) p (1, 0))
        (fun p => fderiv ℝ (planeLift Γ u) p (0, 1)) := by
  rw [ApprovedClassical.actual_form_dictionary Γ hG, actual_smooth_weakEnergy_eq_gradient Γ u hu]

end WP.V5.Stage1.FermiCollar
