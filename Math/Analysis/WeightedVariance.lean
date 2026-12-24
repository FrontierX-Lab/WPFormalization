import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace WP.Analysis

/-- Among constant centers, the mean of a finite positive measure minimizes
its centered integral of the squared distance. -/
theorem integral_sq_sub_mean_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hm : 0 < μ.real univ) {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun z => f z ^ 2) μ) (b : ℝ) :
    (∫ z, (f z - (μ.real univ)⁻¹ * ∫ y, f y ∂μ)^2 ∂μ) ≤ ∫ z, (f z - b)^2 ∂μ := by
  let m := μ.real univ
  let p := ∫ y, f y ∂μ
  let c := m⁻¹ * p
  have hParts (s : ℝ) : (∫ z, (f z - s)^2 ∂μ) =
      (∫ z, f z ^ 2 ∂μ) - 2 * s * p + m * s^2 := by
    have hLin := hf.const_mul (2 * s)
    have hPoly : (fun z => (f z - s)^2) =
        (fun z => f z ^ 2) - (fun z => (2 * s) * f z) + (fun _ => s^2) := by
      funext z
      change (f z - s)^2 = f z ^ 2 - (2 * s) * f z + s^2
      ring
    rw [hPoly, integral_add' (hf2.sub hLin) (integrable_const (s^2)),
      integral_sub' hf2 hLin, integral_const_mul, integral_const, smul_eq_mul]
  change (∫ z, (f z - c)^2 ∂μ) ≤ ∫ z, (f z - b)^2 ∂μ
  rw [hParts c, hParts b]
  have hc : p = m * c := by
    dsimp only [c]
    rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  rw [hc]
  have hSq : 0 ≤ m * (b - c)^2 := mul_nonneg hm.le (sq_nonneg _)
  linarith only [hSq]

/-- An upper measure bound transports a disk variance estimate to the mean of
another finite positive measure on the same domain. -/
theorem integral_sq_sub_mean_le_of_measure_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : 0 < ν.real univ) {M : ℝ} (hM : 0 ≤ M) (hDom : ν ≤ ENNReal.ofReal M • μ)
    {f : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun z => f z ^ 2) μ) :
    (∫ z, (f z - (ν.real univ)⁻¹ * ∫ y, f y ∂ν)^2 ∂ν) ≤
       M * ∫ z, (f z - (μ.real univ)⁻¹ * ∫ y, f y ∂μ)^2 ∂μ := by
  let b := (μ.real univ)⁻¹ * ∫ y, f y ∂μ
  have hFin (g : α → ℝ) (hg : Integrable g μ) : Integrable g (ENNReal.ofReal M • μ) :=
    hg.smul_measure ENNReal.ofReal_ne_top
  have hSq : Integrable (fun z => (f z - b)^2) μ := by
    have hPoly : (fun z => (f z - b)^2) =
        (fun z => f z ^ 2) - (fun z => (2 * b) * f z) + (fun _ => b^2) := by
      funext z
      change (f z - b)^2 = f z ^ 2 - (2 * b) * f z + b^2
      ring
    rw [hPoly]
    exact (hf2.sub (hf.const_mul _)).add (integrable_const _)
  have hu := integral_sq_sub_mean_le hν ((hFin f hf).mono_measure hDom)
    ((hFin _ hf2).mono_measure hDom) b
  refine hu.trans ?_
  have h := integral_mono_measure hDom (ae_of_all _ fun z => sq_nonneg (f z - b)) (hFin _ hSq)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul] at h

end WP.Analysis
