import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A measurable map whose pushforward is bounded by a finite multiple of a
measure preserves strong `L²` convergence of actual representatives. -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 800000

namespace WP.V5.Spectral.OriginalWeakForm

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y}

/-- Strong `L²` convergence on the given measure implies strong convergence
on a dominated pullback, without a finiteness hypothesis on either measure. -/
theorem boundedPullback_tendstoLp (P : X → Y) (hP : Measurable P)
    (c : ℝ≥0) (hc : Measure.map P μ ≤ (c : ℝ≥0∞) • ν)
    (F : ℕ → Y → E) (f : Y → E) (hF : ∀ n, MemLp (F n) 2 ν) (hf : MemLp f 2 ν)
    (hT : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f))) :
    ∃ hPF : ∀ n, MemLp (F n ∘ P) 2 μ,
    ∃ hPf : MemLp (f ∘ P) 2 μ,
      Tendsto (fun n => (hPF n).toLp (F n ∘ P)) atTop (𝓝 (hPf.toLp (f ∘ P))) := by
  have hMem (u : Y → E) (hu : MemLp u 2 ν) : MemLp u 2 (Measure.map P μ) :=
    (hu.smul_measure ENNReal.coe_ne_top).mono_measure hc
  let hPF (n : ℕ) : MemLp (F n ∘ P) 2 μ := (hMem _ (hF n)).comp_of_map hP.aemeasurable
  let hPf : MemLp (f ∘ P) 2 μ := (hMem _ hf).comp_of_map hP.aemeasurable
  have hCoeff : (c : ℝ≥0∞) ^ ((1 / (2 : ℝ≥0∞)).toReal) ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  refine ⟨hPF, hPf, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hPF _ hPf).mpr ?_⟩
  have hNorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf).mp hT
  let C := (c : ℝ≥0∞) ^ ((1 / (2 : ℝ≥0∞)).toReal)
  have hLim : Tendsto (fun n => C * eLpNorm (F n - f) 2 ν) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C) hNorm (Or.inr hCoeff)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ => bot_le) (fun n => ?_)
  have hm := hMem _ ((hF n).sub hf)
  change eLpNorm ((F n - f) ∘ P) 2 μ ≤ _
  rw [← eLpNorm_map_measure hm.aestronglyMeasurable hP.aemeasurable]
  apply (eLpNorm_mono_measure _ hc).trans_eq
  simpa only [C, smul_eq_mul] using eLpNorm_smul_measure_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (F n - f) (c : ℝ≥0∞) ((hF n).sub hf).aestronglyMeasurable

end WP.V5.Spectral.OriginalWeakForm
