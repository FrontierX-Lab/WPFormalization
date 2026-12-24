import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryOffspringTiltedPartition
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryOffspringGenerating
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRedMeanBessel

/-! The true critical arity series minus the actual subcritical child mass
is exactly the red atom series times the original change of fugacity. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot

private abbrev redWeight (k : ℕ) : ℝ := (ordinaryMarkedOffspringWeight (k, 1)).toReal

private theorem ofReal_rawOffspringWeight (k : ℕ) : rawOffspringWeight k ≠ ∞ :=
  ENNReal.ne_top_of_tsum_ne_top (by rw [original_unmarked_offspring_total_one]; simp) k

private theorem marked_redSum (k : ℕ) (t : ℝ≥0∞) :
    (∑' e : ℕ, ordinaryMarkedOffspringWeight (k, e) * t ^ e) =
      ordinaryMarkedOffspringWeight (k, 0) + ordinaryMarkedOffspringWeight (k, 1) * t := by
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
  have hZero (e : ℕ) : ordinaryMarkedOffspringWeight (k, e + 1 + 1) = 0 :=
    ordinaryMarkedOffspringWeight_eq_zero_of_two_le k _ (by omega)
  simp only [hZero, zero_mul, tsum_zero, pow_zero, pow_one, mul_one, add_zero, Nat.zero_add]

private theorem marked_two_weights (k : ℕ) :
    ordinaryMarkedOffspringWeight (k, 0) + ordinaryMarkedOffspringWeight (k, 1) =
      rawOffspringWeight k := by
  have h := marked_redSum k 1
  simp only [one_pow, mul_one, ordinaryMarkedOffspringWeight_arity_marginal] at h
  exact h.symm

private theorem redWeight_le_raw (k : ℕ) : redWeight k ≤ (rawOffspringWeight k).toReal := by
  apply ENNReal.toReal_mono (ofReal_rawOffspringWeight k)
  rw [← marked_two_weights]
  exact le_add_left le_rfl

private theorem arity_pgf_summable {s : ℝ} (hs : s ∈ Icc 0 1) :
    Summable (fun k : ℕ => (rawOffspringWeight k).toReal * s ^ k) := by
  have h : (∑' k : ℕ, rawOffspringWeight k) ≠ ∞ := by
    rw [original_unmarked_offspring_total_one]
    simp
  apply (ENNReal.hasSum_toReal h).summable.of_nonneg_of_le
  · intro k
    exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1 _)
  · intro k
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1 hs.2)

private theorem red_pgf_summable {s : ℝ} (hs : s ∈ Icc 0 1) :
    Summable (fun k : ℕ => redWeight k * s ^ k) :=
  (arity_pgf_summable hs).of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1 _))
    (fun k => mul_le_mul_of_nonneg_right (redWeight_le_raw k) (pow_nonneg hs.1 _))

/-- First red-mark generating function of the original ordinary law. -/
def originalOrdinaryRedOffspringPgf (s : ℝ) : ℝ := ∑' k : ℕ, redWeight k * s ^ k

/-- The true red-mark generating function converges to the true red mean. -/
theorem originalOrdinaryRedOffspringPgf_tendsto :
    Tendsto originalOrdinaryRedOffspringPgf (𝓝[<] (1 : ℝ)) (𝓝 actualBCMarkedRedMean) := by
  rw [actualBCMarkedRedMean_eq_sum_red_weight]
  have hSum : Summable redWeight := by
    simpa only [one_pow, mul_one] using red_pgf_summable (s := 1) ⟨zero_le_one, le_rfl⟩
  unfold originalOrdinaryRedOffspringPgf
  apply tendsto_tsum_of_dominated_convergence hSum
  · intro k
    have hC : Continuous (fun s : ℝ => redWeight k * s ^ k) := by fun_prop
    have hK : Tendsto (fun s : ℝ => redWeight k * s ^ k) (𝓝[<] (1 : ℝ))
        (𝓝 (redWeight k * (1 : ℝ)^k)) := hC.continuousAt.continuousWithinAt
    simpa only [one_pow, mul_one] using hK
  · filter_upwards [(eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hS hs
    intro k
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hS.le _))]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hS.le (mem_Iio.mp hs).le)

/-- Relative to the true critical value, the loss in the original black
arity generating function is exactly the tilted red contribution. -/
theorem originalOrdinaryOffspringPgf_subcritical_identity (x v : ℝ) (hx : 0 ≤ x)
    (hv : v ∈ Icc 0 ordinaryQ)
    (hPart : ordinaryHalfPartition (ENNReal.ofReal x) = ENNReal.ofReal v) :
    originalOrdinaryOffspringPgf (v / ordinaryQ) - v / ordinaryQ =
      (1 - x / xiCrit) * originalOrdinaryRedOffspringPgf (v / ordinaryQ) := by
  let s := v / ordinaryQ
  let t := x / xiCrit
  have hQ := NativeQ.ordinaryQ_pos
  have hX := CoefficientRoot.criticalXi_native_pos
  have hs : s ∈ Icc 0 1 :=
    ⟨div_nonneg hv.1 hQ.le, (div_le_one hQ).mpr hv.2⟩
  have ht : 0 ≤ t := div_nonneg hx hX.le
  have h := ordinaryHalfPartition_tilted_marked_offspring (ENNReal.ofReal x)
  rw [hPart, ← ENNReal.ofReal_div_of_pos hQ, ← ENNReal.ofReal_div_of_pos hX] at h
  change ENNReal.ofReal s = ∑' k : ℕ, ∑' e : ℕ, ordinaryMarkedOffspringWeight (k, e) *
    ENNReal.ofReal t ^ e * ENNReal.ofReal s ^ k at h
  simp_rw [ENNReal.tsum_mul_right, marked_redSum] at h
  have hFinite (k : ℕ) : ((ordinaryMarkedOffspringWeight (k, 0) +
      ordinaryMarkedOffspringWeight (k, 1) * ENNReal.ofReal t) * ENNReal.ofReal s ^ k) ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ordinaryMarkedOffspringWeight_ne_top k 0,
      ENNReal.mul_ne_top (ordinaryMarkedOffspringWeight_ne_top k 1) ENNReal.ofReal_ne_top⟩)
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hs.1, ENNReal.tsum_toReal_eq hFinite] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal hs.1,
    ENNReal.toReal_add (ordinaryMarkedOffspringWeight_ne_top _ 0)
      (ENNReal.mul_ne_top (ordinaryMarkedOffspringWeight_ne_top _ 1) ENNReal.ofReal_ne_top)] at hr
  have hRewrite (k : ℕ) : ((ordinaryMarkedOffspringWeight (k, 0)).toReal +
      redWeight k * t) * s^k = (rawOffspringWeight k).toReal * s^k -
        (1-t) * (redWeight k * s^k) := by
    rw [← marked_two_weights, ENNReal.toReal_add (ordinaryMarkedOffspringWeight_ne_top _ 0)
      (ordinaryMarkedOffspringWeight_ne_top _ 1)]
    dsimp only [redWeight]
    ring
  simp_rw [hRewrite] at hr
  rw [(arity_pgf_summable hs).tsum_sub ((red_pgf_summable hs).mul_left (1-t)), tsum_mul_left] at hr
  change originalOrdinaryOffspringPgf s - s = (1-t) * originalOrdinaryRedOffspringPgf s
  rw [originalOrdinaryOffspringPgf, originalOrdinaryRedOffspringPgf]
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
