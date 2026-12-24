import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Measured square-integrable kernels acting on pairs of original L²
test functions. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- Cauchy–Schwarz and the exact product area control the two-sided
pairing of any square-integrable scalar kernel. -/
theorem square_kernel_pair_bound {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (K : X × Y → ℂ) (v : X → ℂ) (u : Y → ℂ)
    (hK : MemLp K 2 (μ.prod ν)) (hv : MemLp v 2 μ) (hu : MemLp u 2 ν) :
    Integrable (fun p : X × Y => star (v p.1) * (K p * u p.2)) (μ.prod ν) ∧
      ‖∫ x, (∫ y, star (v x) * (K (x,y) * u y) ∂ν) ∂μ‖ ≤
        Real.sqrt (∫ p, ‖K p‖ ^ 2 ∂μ.prod ν) *
          (Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) * Real.sqrt (∫ y, ‖u y‖ ^ 2 ∂ν)) := by
  let F (p : X × Y) := star (v p.1) * u p.2
  have hvI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have huI := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hvM := hv.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν))
  have huM := hu.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν))
  have hFM : AEStronglyMeasurable F (μ.prod ν) := hvM.star.mul huM
  have hFI : MemLp F 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq_norm hFM).mpr
    simpa only [F,norm_mul,norm_star,mul_pow] using hvI.mul_prod huI
  have hP : Integrable (fun p => K p * F p) (μ.prod ν) := hK.integrable_mul hFI
  have hEq (p : X × Y) : star (v p.1) * (K p * u p.2) = K p * F p := by
    dsimp only [F]
    ring
  have hQ : Integrable (fun p : X × Y => star (v p.1) * (K p * u p.2)) (μ.prod ν) := by
    simpa only [hEq] using hP
  refine ⟨hQ,?_⟩
  rw [← integral_prod _ hQ]
  simp_rw [hEq]
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    Real.HolderConjugate.two_two (hTwo.symm ▸ hK) (hTwo.symm ▸ hFI)
  have hNorm : (∫ p, ‖F p‖ ^ 2 ∂μ.prod ν) =
      (∫ x, ‖v x‖ ^ 2 ∂μ) * (∫ y, ‖u y‖ ^ 2 ∂ν) := by
    simpa only [F,norm_mul,norm_star,mul_pow] using integral_prod_mul (μ := μ) (ν := ν)
      (fun x => ‖v x‖ ^ 2) (fun y => ‖u y‖ ^ 2)
  calc
    _ ≤ ∫ p, ‖K p * F p‖ ∂μ.prod ν := norm_integral_le_integral_norm _
    _ = ∫ p, ‖K p‖ * ‖F p‖ ∂μ.prod ν := by simp only [norm_mul]
    _ ≤ _ := by
      have hNv : 0 ≤ ∫ x, ‖v x‖ ^ 2 ∂μ :=
        integral_nonneg fun _ => sq_nonneg _
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hNorm, Real.sqrt_mul hNv]
        using hHolder

end WP.V5.Spectral.SchulzeExact
