module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Order.Field

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace WP.V5.Spectral.CuspPointH1

local notation "Plane" => ℝ × ℝ

private def shrinkingBall (n : ℕ) : Set Plane := closedBall 0 ((n : ℝ) + 1)⁻¹

private theorem volume_plane_closedBall (r : ℝ) :
    (volume : Measure Plane) (closedBall 0 r) = ENNReal.ofReal (2 * r) ^ 2 := by
  change (volume : Measure Plane) (closedBall ((0 : ℝ), (0 : ℝ)) r) = _
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall, pow_two]

private theorem volume_shrinkingBall (n : ℕ) :
    (volume : Measure Plane) (shrinkingBall n) =
      ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2) * volume (closedBall (0 : Plane) 1) := by
  rw [shrinkingBall, volume_plane_closedBall, volume_plane_closedBall, mul_one,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_pow,
    ENNReal.ofReal_pow (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹) 2, mul_comm]

private theorem volume_shrinkingBall_tendsto :
    Tendsto (fun n ↦ (volume : Measure Plane) (shrinkingBall n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hinv.pow 2)
  have hm := ENNReal.Tendsto.mul_const (b := (volume : Measure Plane) (closedBall 0 1)) hs
    (Or.inr measure_closedBall_lt_top.ne)
  simpa only [volume_shrinkingBall, zero_mul] using hm

private theorem eLpNorm_on_shrinkingBall {μ : Measure Plane}
    (hμ : μ ≤ volume) (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (a : Plane → ℝ)
    (ha : Continuous a) (hbound : ∀ p, ‖a p‖ ≤ c * ((n : ℝ) + 1)) :
    eLpNorm a 2 (μ.restrict (shrinkingBall n)) ≤
      (volume (closedBall (0 : Plane) 1) : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal c := by
  let t : ℝ := (n : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hball : (μ.restrict (shrinkingBall n)) univ ≤
      ENNReal.ofReal (t⁻¹ ^ 2) * volume (closedBall (0 : Plane) 1) := by
    rw [Measure.restrict_apply_univ]
    exact (hμ (shrinkingBall n)).trans_eq (volume_shrinkingBall n)
  have hpow : (ENNReal.ofReal (t⁻¹ ^ 2)) ^ (2 : ℝ)⁻¹ = ENNReal.ofReal t⁻¹ := by
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr ht.le) 2, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hinv : ENNReal.ofReal t⁻¹ * ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one]
  calc
    eLpNorm a 2 (μ.restrict (shrinkingBall n)) ≤
        ((μ.restrict (shrinkingBall n)) univ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (c * t) := by
      simpa using eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
        (μ := μ.restrict (shrinkingBall n)) ha.aestronglyMeasurable
        (.of_forall hbound)
    _ ≤ (ENNReal.ofReal (t⁻¹ ^ 2) * volume (closedBall (0 : Plane) 1)) ^ (2 : ℝ)⁻¹ *
        ENNReal.ofReal (c * t) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hpow, ENNReal.ofReal_mul hc]
      calc
        _ = (ENNReal.ofReal t⁻¹ * ENNReal.ofReal t) *
            ((volume (closedBall (0 : Plane) 1) : ℝ≥0∞) ^ (2 : ℝ)⁻¹ *
              ENNReal.ofReal c) := by ac_rfl
        _ = _ := by rw [hinv, one_mul]

theorem holderTriple_two_two : ENNReal.HolderTriple 2 2 1 := by
  constructor
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
    ← ENNReal.ofReal_add (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  norm_num

/-- Pairing an L² function with tests bounded by the inverse radius of their
shrinking support tends to zero in the plane. The reference measure may be a
restriction of the original Lebesgue measure. -/
theorem tendsto_integral_smul_of_shrinking_support {μ : Measure Plane}
    (hμ : μ ≤ volume) {f : Plane → ℂ} (hf : MemLp f 2 μ)
    {c : ℝ} (hc : 0 ≤ c) (a : ℕ → Plane → ℝ)
    (ha : ∀ n, Continuous (a n))
    (hs : ∀ n, tsupport (a n) ⊆ closedBall 0 ((n : ℝ) + 1)⁻¹)
    (hbound : ∀ n p, ‖a n p‖ ≤ c * ((n : ℝ) + 1)) :
    Tendsto (fun n ↦ ∫ p, a n p • f p ∂μ) atTop (𝓝 0) := by
  let C : ℝ≥0∞ := (volume (closedBall (0 : Plane) 1) : ℝ≥0∞) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal c
  have hC : C ≠ ∞ := by
    dsimp [C]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      measure_closedBall_lt_top.ne) ENNReal.ofReal_ne_top
  have hμsmall : Tendsto (fun n ↦ μ (shrinkingBall n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds volume_shrinkingBall_tendsto
      (fun _ ↦ zero_le) (fun n ↦ hμ (shrinkingBall n))
  have hsqueeze : Tendsto (fun n ↦ eLpNorm f 2 (μ.restrict (shrinkingBall n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hf.tendsto_eLpNorm_restrict_zero (by norm_num) (by simp)).comp hμsmall)
      (fun _ ↦ zero_le) ?_
    intro n
    exact le_iSup₂ (f := fun s (_ : μ s ≤ μ (shrinkingBall n)) ↦ eLpNorm f 2 (μ.restrict s))
      (shrinkingBall n) le_rfl
  have hlim : Tendsto (fun n ↦ (C * eLpNorm f 2 (μ.restrict (shrinkingBall n))).toReal)
      atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul (a := C) hsqueeze (Or.inr hC)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (by simpa only [mul_zero] using hmul)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  let ν := μ.restrict (shrinkingBall n)
  have hh : ∫ p, a n p • f p ∂μ = ∫ p, a n p • f p ∂ν := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hs n h)), zero_smul]
  have hmeas : AEStronglyMeasurable (fun p ↦ a n p • f p) ν :=
    (ha n).aestronglyMeasurable.smul (hf.restrict _).aestronglyMeasurable
  let : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two
  have hH : eLpNorm (fun p ↦ a n p • f p) 1 ν ≤ C * eLpNorm f 2 ν :=
    (eLpNorm_smul_le_mul_eLpNorm (ha n).aestronglyMeasurable (hf.restrict _).aestronglyMeasurable).trans
      (by gcongr; exact eLpNorm_on_shrinkingBall hμ c hc n (a n) (ha n) (hbound n))
  rw [hh]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_enorm hmeas, ← eLpNorm_one_eq_lintegral_enorm hmeas]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (hf.restrict _).eLpNorm_ne_top) hH

end WP.V5.Spectral.CuspPointH1
