import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualGradientLocalConvergence
import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualPlaneMassLocalConvergence
import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing

/-! Finite original spectral form energy produces the original distributional
weak gradient and bounds its exact fundamental-domain energy. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.DenseSpectral.ActualDualEnergy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))

set_option maxHeartbeats 1500000 in
/-- The original weak energy is bounded by the original dual form. -/
theorem weakEnergy_le_dualEnergy (u : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) : weakEnergy Γ u ≤ energy Γ hG (hu.toLp u) := by
  by_cases h : energy Γ hG (hu.toLp u) = ∞
  · rw [h]; exact le_top
  obtain ⟨W⟩ := exists_actualFormGradientLimit Γ hG (hu.toLp u) (lt_top_iff_ne_top.mpr h)
  let J (n : ℕ) := normalizedLiftGradient Γ (W.smooth n)
  let gx := planeGradientComponent W.gradient 0
  let gy := planeGradientComponent W.gradient 1
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hApprox := localL2Tendsto_planeLift Γ W.smooth u (fun n => (W.smoothness n).2) hu W.tendstoMass
  have hx := W.localL2Tendsto_gradient Γ hG 0
  have hy := W.localL2Tendsto_gradient Γ hG 1
  have hD (n : ℕ) : WeakGradientOn upperPlane (planeLift Γ (W.smooth n))
      (planeGradientComponent (J n) 0) (planeGradientComponent (J n) 1) := by
    have hs : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (W.smooth n))
        UpperHalfPlane.upperHalfPlaneSet := (W.smoothness n).1.of_le (by simp)
    refine weakGradientOn_congr_gradient_ae
      (weakGradientOn_of_C1 hO _ (contDiffOn_planeLift_one Γ _ hs)) ?_ ?_
    · exact (ae_restrict_mem hO.measurableSet).mono fun p hp =>
        (planeGradientComponent_of_smooth Γ _ hs hp).1.symm
    · exact (ae_restrict_mem hO.measurableSet).mono fun p hp =>
        (planeGradientComponent_of_smooth Γ _ hs hp).2.symm
  have hW : IsWeakGradient Γ u gx gy := weakGradientOn_of_localL2Tendsto upperPlane hO
    (fun n => planeLift Γ (W.smooth n)) (fun n => planeGradientComponent (J n) 0)
    (fun n => planeGradientComponent (J n) 1) (planeLift Γ u) gx gy hApprox hx hy hD
  have hE : gradientEnergy Γ gx gy = energy Γ hG (hu.toLp u) := by
    unfold gx gy
    rw [normalized_gradientEnergy Γ, lintegral_norm_sq_eq W.gradientFD, W.energyEq,
      ENNReal.ofReal_toReal h]
  rw [← hE]
  exact iInf_le_of_le gx (iInf_le_of_le gy (iInf_le _ hW))


end WP.V5.Spectral.OriginalWeakForm
