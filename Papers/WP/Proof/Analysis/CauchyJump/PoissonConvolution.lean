module

public import Papers.WP.Proof.Analysis.CauchyJump.RealPoissonKernel
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff Convolution

namespace WP.V5.Task2.CriticalMoving.CauchyJump

private theorem poissonDensity_mul_arg {h : ℝ} (hh : 0 < h) (x : ℝ) :
    poissonDensity h (h * x) = h⁻¹ * poissonDensity 1 x := by
  have h1 : x ^ 2 + 1 ≠ 0 := by positivity
  have hhx : (h * x) ^ 2 + h ^ 2 ≠ 0 := by positivity
  unfold poissonDensity
  field_simp [Real.pi_ne_zero, hh.ne', h1, hhx]

/-- Convolution of the original real test with the normalized real Poisson
kernel. -/
def poissonConvolution (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  poissonDensity h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem poissonConvolution_eq_average {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (x : ℝ) :
    poissonConvolution h f x = ∫ t, poissonDensity 1 t * f (x - h * t) := by
  rw [poissonConvolution, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc
    _ = h • ∫ t, poissonDensity h (h * t) * f (x - h * t) := by
      have hScale := Measure.integral_comp_mul_left (fun t : ℝ ↦ poissonDensity h t * f (x - t)) h
      simp only [abs_of_pos (inv_pos.mpr hh)] at hScale
      rw [hScale, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ by
        change h • (poissonDensity h (h * t) * f (x - h * t)) =
          poissonDensity 1 t * f (x - h * t)
        rw [poissonDensity_mul_arg hh, smul_eq_mul, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ hh.ne', one_mul]

theorem poissonConvolution_contDiff {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (poissonConvolution h f) :=
  hfc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (poissonDensity_integrable hh).locallyIntegrable hf

theorem contDiff_iteratedDeriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_equiv_comp]
  let L := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.toContinuousLinearEquiv
  exact L.toContinuousLinearMap.contDiff.comp (hf.iteratedFDeriv_right (by simp))

theorem hasCompactSupport_iteratedDeriv_real {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (hf.iteratedFDeriv (𝕜 := ℝ) n).comp_left (map_zero _)

/-- Every real derivative of the smooth compact test commutes with Poisson
convolution. -/
theorem iteratedDeriv_poissonConvolution {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (n : ℕ) :
    iteratedDeriv n (poissonConvolution h f) = poissonConvolution h (iteratedDeriv n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedDeriv_succ, ih]
    funext x
    have hC : ContDiff ℝ 1 (iteratedDeriv n f) := (contDiff_iteratedDeriv_real hf n).of_le (by simp)
    have hSupp : HasCompactSupport (iteratedDeriv n f) := hasCompactSupport_iteratedDeriv_real hfc n
    exact (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (poissonDensity_integrable hh).locallyIntegrable hSupp hC x).deriv

end WP.V5.Task2.CriticalMoving.CauchyJump
