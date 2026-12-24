import Mathlib

noncomputable section
namespace WP.V5.Spectral.RetainedMassSource
open MeasureTheory

/-- The complex inner-product normalization is the literal squared L2 mass.
This equality uses no choice of eigenbasis or spectral multiplicity index. -/
theorem integral_inner_self_eq_normSq {E:Type*}[MeasurableSpace E]
    (μ:Measure E)(φ:E→ℂ) :
    (∫p,star (φ p)*φ p ∂μ)=((∫p,Complex.normSq (φ p) ∂μ):ℂ) := by
  simp only [←starRingEnd_apply,←Complex.normSq_eq_conj_mul_self,integral_complex_ofReal]

theorem normSq_integrable_of_memLp {E:Type*}[MeasurableSpace E]
    (μ:Measure E)(φ:E→ℂ)(hφ:MemLp φ 2 μ) :
    Integrable (fun p=>Complex.normSq (φ p)) μ := by
  simpa only [Complex.normSq_eq_norm_sq] using
    hφ.integrable_norm_pow (by norm_num : (2:ℕ)≠0)

/-- Every restriction of an actual unit L2 function has mass in [0,1].
Integrability is obtained from MemLp, before using the integral bound. -/
theorem restricted_unit_mass {E:Type*}[MeasurableSpace E]
    (μ:Measure E)(φ:E→ℂ)(s:Set E)(hφ:MemLp φ 2 μ)
    (hunit:(∫p,Complex.normSq (φ p) ∂μ)=1) :
    0 ≤ (∫p in s,Complex.normSq (φ p) ∂μ) ∧
      (∫p in s,Complex.normSq (φ p) ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg (fun p=>Complex.normSq_nonneg _),?_⟩
  rw [←hunit]
  exact setIntegral_le_integral (normSq_integrable_of_memLp μ φ hφ)
    (ae_of_all _ (fun p=>Complex.normSq_nonneg _))

end WP.V5.Spectral.RetainedMassSource
