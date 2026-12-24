import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLimit
import Papers.WP.Proof.Geometry.ActualWeakGradient.FiniteLinearSupport
import Papers.WP.Proof.Spectral.Cusps.ShortPantsReflectionForm

/-! Exact parallelogram identity for the actual weak form, and
orthogonality of the two subspaces of a form-preserving reflection. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def weakTrialDensity (a b : Plane → ℂ) (z : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (z.im ^ 2 * (‖a (z.re,z.im)‖ ^ 2 + ‖b (z.re,z.im)‖ ^ 2))

private theorem weakTrialDensity_parallelogram (a b c d : Plane → ℂ) (z : ℍ) :
    weakTrialDensity (a+c) (b+d) z + weakTrialDensity (a-c) (b-d) z =
      2 * (weakTrialDensity a b z + weakTrialDensity c d z) := by
  let p : Plane := (z.re,z.im)
  have hx := parallelogram_law_with_norm ℂ (a p) (c p)
  have hy := parallelogram_law_with_norm ℂ (b p) (d p)
  simp only [weakTrialDensity,Pi.add_apply,Pi.sub_apply]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  dsimp only [p] at hx hy
  calc
    _ = z.im ^ 2 * ((‖a (z.re,z.im) + c (z.re,z.im)‖ ^ 2 +
          ‖a (z.re,z.im) - c (z.re,z.im)‖ ^ 2) +
        (‖b (z.re,z.im) + d (z.re,z.im)‖ ^ 2 +
          ‖b (z.re,z.im) - d (z.re,z.im)‖ ^ 2)) := by ring
    _ = _ := by rw [hx,hy]; ring

/-- The parallelogram identity for the literal form, on the same
complete surface, with the actual weak gradients of both representatives. -/
theorem actual_weakEnergy_parallelogram {u v : OrbitSurface Γ → ℂ}
    {a b c d : Plane → ℂ} (hu : IsWeakGradient Γ u a b) (hv : IsWeakGradient Γ v c d) :
    weakEnergy Γ (u+v) + weakEnergy Γ (u-v) =
      2 * (weakEnergy Γ u + weakEnergy Γ v) := by
  have hU : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hAdd : IsWeakGradient Γ (u+v) (a+c) (b+d) := by
    apply weakGradientOn_congr_function hU.measurableSet ?_ (weak_gradient_add hU hu hv)
    intro p hp
    have hy : 0 < p.2 := hp
    simp only [planeLift,WP.V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift,
      dite_eq_left hy, Pi.add_apply]
  have hSub : IsWeakGradient Γ (u-v) (a-c) (b-d) := by
    apply weakGradientOn_congr_function hU.measurableSet ?_
      (WP.Spectral.RelativeGeodesic.actual_weakGradientOn_sub hU hu hv)
    intro p hp
    have hy : 0 < p.2 := hp
    simp only [planeLift,WP.V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift,
      dite_eq_left hy, Pi.sub_apply]
  rw [weakEnergy_eq_gradientEnergy Γ hAdd,weakEnergy_eq_gradientEnergy Γ hSub,
    weakEnergy_eq_gradientEnergy Γ hu, weakEnergy_eq_gradientEnergy Γ hv]
  let μ := volume.restrict (OrbitSurface.fundamentalDomain Γ)
  have ha : AEMeasurable (weakTrialDensity a b) μ :=
    (actual_whole_weak_density_aemeasurable Γ u a b hu).restrict
  have hAddM : AEMeasurable (weakTrialDensity (a+c) (b+d)) μ :=
    (actual_whole_weak_density_aemeasurable Γ (u+v) (a+c) (b+d) hAdd).restrict
  change (∫⁻ z, weakTrialDensity (a+c) (b+d) z ∂μ) +
      (∫⁻ z, weakTrialDensity (a-c) (b-d) z ∂μ) =
    2 * ((∫⁻ z, weakTrialDensity a b z ∂μ) + ∫⁻ z, weakTrialDensity c d z ∂μ)
  have hIntAdd := lintegral_add_left' hAddM (weakTrialDensity (a-c) (b-d))
  have hIntOriginal := lintegral_add_left' ha (weakTrialDensity c d)
  rw [← hIntAdd, ← hIntOriginal, ← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall (weakTrialDensity_parallelogram a b c d)

/-- An even and an odd surface representative have exactly diagonal
weak energy under a genuine form-preserving involution. -/
theorem actual_weakEnergy_even_add_odd_eq
    (σ : OrbitSurface Γ → OrbitSurface Γ)
    (hPres : ∀ f : OrbitSurface Γ → ℂ, weakEnergy Γ (f ∘ σ) = weakEnergy Γ f)
    {u v : OrbitSurface Γ → ℂ} {a b c d : Plane → ℂ}
    (hu : IsWeakGradient Γ u a b) (hv : IsWeakGradient Γ v c d)
    (hEven : u ∘ σ = u) (hOdd : v ∘ σ = -v) :
    weakEnergy Γ (u+v) = weakEnergy Γ u + weakEnergy Γ v := by
  have h : (u+v) ∘ σ = u-v := by
    rw [show (u+v) ∘ σ = u ∘ σ + v ∘ σ from rfl, hEven,hOdd,sub_eq_add_neg]
  have he := hPres (u+v)
  rw [h] at he
  have hp := actual_weakEnergy_parallelogram Γ hu hv
  rw [he,←two_mul] at hp
  exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hp

end WP.V5.Spectral.ShortPantsResidual
