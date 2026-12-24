import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalAngularGreenInverse
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalSphericalStrongContinuity

/-! Bochner realization of the Green weight on the actual original
spherical operators and their literal area L² space. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups InnerProductSpace ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving WP.V5.AmbientSpectral

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "ν" => (volume.restrict (Ioi (0 : ℝ)))
local notation "A" => originalNativeAngularMean Γ l
local notation "S" => originalNativeSphericalAverage Γ l

/-- The free Green profile multiplied by the true radial area density. -/
def freeHyperbolicGreenWeight (s : ℝ) (r : ℝ) : ℂ :=
  ((2 * Real.pi * Real.sinh r : ℝ) : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r

theorem free_hyperbolic_green_weight_integrable (s : ℝ) (hs : 1 < s) :
    Integrable (freeHyperbolicGreenWeight s) ν := by
  have h := (free_hyperbolic_green_density_integrable s hs).const_mul ((2 * Real.pi : ℝ) : ℂ)
  convert h using 1
  funext r
  unfold freeHyperbolicGreenWeight
  push_cast
  ring

private theorem free_hyperbolic_green_weight_continuousOn (s : ℝ) (hs : 1 < s) :
    ContinuousOn (freeHyperbolicGreenWeight s) (Ioi 0) := by
  intro r hr
  have hG : ContinuousAt (freeHyperbolicGreenProfile (s : ℂ)) r :=
    (free_hyperbolic_green_profile_hasDerivAt s r (zero_lt_one.trans hs) hr).continuousAt
  have hc : Continuous (fun q : ℝ => ((2 * Real.pi * Real.sinh q : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sinh)
  exact (hc.continuousAt.mul hG).continuousWithinAt

theorem original_green_spherical_path_integrable (s : ℝ) (hs : 1 < s) (x : H) :
    Integrable (fun r : ℝ => freeHyperbolicGreenWeight s r • S r x) ν := by
  have hMeas : AEStronglyMeasurable (fun r : ℝ => freeHyperbolicGreenWeight s r • S r x) ν :=
    ((free_hyperbolic_green_weight_continuousOn s hs).smul
      (original_native_spherical_continuous Γ l x).continuousOn).aestronglyMeasurable measurableSet_Ioi
  apply ((free_hyperbolic_green_weight_integrable s hs).norm.mul_const ‖x‖).mono' hMeas
  exact ae_of_all ν (fun r => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_originalNativeSphericalAverage_apply_le Γ l r x) (norm_nonneg _))

/-- Bochner integration of the genuine spherical contractions against
the physical Green weight gives a bounded original L² operator. -/
def originalGreenSphericalOperator (s : ℝ) (hs : 1 < s) : H →L[ℂ] H := by
  let I (x : H) := ∫ r, freeHyperbolicGreenWeight s r • S r x ∂ν
  let K : H →ₗ[ℂ] H :=
    { toFun := I
      map_add' := by
        intro x y
        simp only [I,map_add,smul_add]
        exact integral_add (original_green_spherical_path_integrable Γ l s hs x)
          (original_green_spherical_path_integrable Γ l s hs y)
      map_smul' := by
        intro c x
        change I (c • x) = c • I x
        simp_rw [I,map_smul,smul_comm (freeHyperbolicGreenWeight s _) c,integral_smul] }
  apply K.mkContinuous (∫ r, ‖freeHyperbolicGreenWeight s r‖ ∂ν)
  intro x
  change ‖I x‖ ≤ _
  calc
    _ ≤ ∫ r, ‖freeHyperbolicGreenWeight s r • S r x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ r, ‖freeHyperbolicGreenWeight s r‖ * ‖x‖ ∂ν := by
      apply integral_mono (original_green_spherical_path_integrable Γ l s hs x).norm
        ((free_hyperbolic_green_weight_integrable s hs).norm.mul_const ‖x‖)
      intro r
      change ‖freeHyperbolicGreenWeight s r • S r x‖ ≤ ‖freeHyperbolicGreenWeight s r‖ * ‖x‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_originalNativeSphericalAverage_apply_le Γ l r x) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]

@[simp]
theorem original_green_spherical_operator_apply (s : ℝ) (hs : 1 < s) (x : H) :
    originalGreenSphericalOperator Γ l s hs x =
      ∫ r, freeHyperbolicGreenWeight s r • S r x ∂ν := rfl

end WP.V5.Spectral.SchulzeExact
