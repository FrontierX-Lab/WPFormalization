import Papers.WP.Proof.Spectral.CriticalMatching.Projection.ActualWindowProjection
import Papers.WP.Proof.Spectral.CriticalMatching.Projection.FiniteColumnBound
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservationExclusion

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalProjection
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The literal finite linear combination of the actual L2 test functions. -/
def actualTrialMap {k : ℕ} (f : Fin k → ActualPDE.L2Space Γ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] ActualPDE.L2Space Γ :=
  ∑ i, (EuclideanSpace.proj (𝕜 := ℂ) i).smulRight (f i)

theorem actualTrialMap_apply {k : ℕ} (f : Fin k → ActualPDE.L2Space Γ)
    (a : EuclideanSpace ℂ (Fin k)) : actualTrialMap Γ f a = ∑ i, a i • f i := by
  simp only [actualTrialMap,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

theorem observation_trial_eq_id {k : ℕ}
    (h f : Fin k → ActualPDE.L2Space Γ)
    (hobs : ∀ i j, inner ℂ (h i) (f j) = if i=j then 1 else 0) :
    (actualCuspObservation Γ h).comp (actualTrialMap Γ f) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k)) := by
  classical
  apply ContinuousLinearMap.ext
  intro a
  apply PiLp.ext
  intro i
  change inner ℂ (h i) (actualTrialMap Γ f a) = a i
  rw [actualTrialMap_apply]
  simp [inner_sum,inner_smul_right,hobs]

variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (t : ℝ)
variable [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]

/-- The projected map is CONSTRUCTED using the actual Mathlib orthogonal
projection, not supplied as an arbitrary map into the window. -/
def actualProjectedTrialMap {k : ℕ} (f : Fin k → ActualPDE.L2Space Γ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] actualWindowSpace Γ hG t :=
  (actualWindowProjectionOnto Γ hG t).comp (actualTrialMap Γ f)

theorem observation_projection_error_apply {k : ℕ}
    (h f : Fin k → ActualPDE.L2Space Γ)
    (hTF : (actualCuspObservation Γ h).comp (actualTrialMap Γ f) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k)))
    (a : EuclideanSpace ℂ (Fin k)) :
    (((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL).comp
      (actualProjectedTrialMap Γ hG t f) -
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))) a =
      actualCuspObservation Γ h (∑ i, a i • (actualWindowProjection Γ hG t (f i)-f i)) := by
  have hFa : actualCuspObservation Γ h (actualTrialMap Γ f a) = a :=
    congrArg (fun M : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) => M a) hTF
  change actualCuspObservation Γ h (actualWindowProjection Γ hG t (actualTrialMap Γ f a)) - a = _
  calc
    _ = actualCuspObservation Γ h (actualWindowProjection Γ hG t (actualTrialMap Γ f a)) -
        actualCuspObservation Γ h (actualTrialMap Γ f a) :=
      congrArg (fun z => actualCuspObservation Γ h
        (actualWindowProjection Γ hG t (actualTrialMap Γ f a))-z) hFa.symm
    _ = actualCuspObservation Γ h
        (actualWindowProjection Γ hG t (actualTrialMap Γ f a)-actualTrialMap Γ f a) :=
      (map_sub _ _ _).symm
    _ = _ := by
      apply congrArg (actualCuspObservation Γ h)
      rw [actualTrialMap_apply,map_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_sub]

/-- Exact source square-root-k observation error, with the real P and F.
Only the per-test-function projection errors remain to be supplied analytically. -/
theorem observation_projected_trial_error_bound {k : ℕ}
    (h f : Fin k → ActualPDE.L2Space Γ) (ho : Orthonormal ℂ h)
    (hobs : ∀ i j, inner ℂ (h i) (f j) = if i=j then 1 else 0)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (herror : ∀ i, ‖actualWindowProjection Γ hG t (f i)-f i‖ ≤ ρ) :
    ‖((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL).comp
      (actualProjectedTrialMap Γ hG t f) -
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖ ≤ Real.sqrt k * ρ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hρ)
  intro a
  rw [observation_projection_error_apply Γ hG t h f (observation_trial_eq_id Γ h f hobs)]
  calc
    _ ≤ ‖∑ i, a i • (actualWindowProjection Γ hG t (f i)-f i)‖ := by
      calc
        _ ≤ ‖actualCuspObservation Γ h‖ *
            ‖∑ i, a i • (actualWindowProjection Γ hG t (f i)-f i)‖ :=
          (actualCuspObservation Γ h).le_opNorm _
        _ ≤ 1 * ‖∑ i, a i • (actualWindowProjection Γ hG t (f i)-f i)‖ :=
          mul_le_mul_of_nonneg_right (actualCuspObservation_norm_le_one Γ h ho) (norm_nonneg _)
        _ = _ := one_mul _
    _ ≤ (Real.sqrt k * ρ) * ‖a‖ := norm_euclidean_sum_le _ ρ hρ herror a

theorem actual_projected_trials_exclude_cuspidal
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] (C : Cusps.CuspAtlas Γ) {k : ℕ}
    (h f : Fin k → ActualPDE.L2Space Γ) (ho : Orthonormal ℂ h)
    (hcusp : ∀ i, h i ∈ (Cusps.cuspidalSubspace C)ᗮ)
    (hobs : ∀ i j, inner ℂ (h i) (f j) = if i=j then 1 else 0)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (herror : ∀ i, ‖actualWindowProjection Γ hG t (f i)-f i‖ ≤ ρ)
    (hdim : Module.finrank ℂ (actualWindowSpace Γ hG t) = k)
    (hsmall : Real.sqrt k * ρ < 1) :
    Cusps.cuspidalLowMeasure C hG {e | e.val ≤ t} = 0 := by
  exact cuspidal_window_zero_of_near_identity Γ C hG t h hcusp
    (actualProjectedTrialMap Γ hG t f) hdim
    ((observation_projected_trial_error_bound Γ hG t h f ho hobs ρ hρ herror).trans_lt hsmall)

end WP.V5.Stage1.CriticalProjection
