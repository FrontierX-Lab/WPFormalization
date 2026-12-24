import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeCharacteristic
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeCovariance

/-! The finite-dimensional characteristic limit for the centered projection
of an odd walk at any list of physical observation times. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open Filter
open scoped Topology unitInterval

variable {k : ℕ} (t : Fin k → I) (c : Fin k → ℝ)

def coeff (m : ℕ) (i : Fin (2 * m + 1)) : ℝ := ∑ j, c j * weightAt (t j) i

def bridgeVariance : ℝ :=
  ∑ i, ∑ j, c i * c j * (min (t i).val (t j).val - (t i).val * (t j).val)

theorem coeff_sum (m : ℕ) : ∑ i, coeff t c m i = 0 := by
  unfold coeff
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, weightAt_zero, mul_zero, Finset.sum_const_zero]

theorem coeff_bound (m : ℕ) (i : Fin (2 * m + 1)) :
    |coeff t c m i| ≤ (∑ j, |c j|) * ratio m := by
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (weightAt_bound _ _) (abs_nonneg _)

theorem coeff_projection {m : ℕ} (w : OddBridge m) :
    projection (coeff t c m) w =
      (∑ i, c i * w.rootedPath.1 (t i)) + ratio m * ∑ i, c i * (t i).val := by
  simp only [projection, coeff, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ j, weightAt (t i) j * w.step j) = _ from weightAt_projection (t i) w]
  ring

theorem coeff_energy (m : ℕ) :
    energy (coeff t c m) = ∑ i, ∑ j, c i * c j *
      ∑ r : Fin (2 * m + 1), weightAt (t i) r * weightAt (t j) r := by
  have h (r : Fin (2 * m + 1)) : (coeff t c m r) ^ 2 =
      ∑ i, ∑ j, c i * c j * (weightAt (t i) r * weightAt (t j) r) := by
    rw [coeff, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [energy, h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem coeff_energy_limit :
    Tendsto (fun m => energy (coeff t c m)) atTop (𝓝 (bridgeVariance t c)) := by
  simp_rw [coeff_energy, bridgeVariance]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (weightAt_limit (t i) (t j)).const_mul (c i * c j)

private theorem bound_limit (C : ℝ) :
    Tendsto (fun m : ℕ => 16 * ((2 * m + 1 : ℕ) : ℝ) * (C * ratio m) ^ 3 +
      3 * energy (coeff t c m) / ((2 * m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h (m : ℕ) : 16 * ((2 * m + 1 : ℕ) : ℝ) * (C * ratio m) ^ 3 =
      (16 * C ^ 3) * ratio m := by
    rw [mul_pow, pow_succ (ratio m) 2, ratio_sq]
    have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [h, div_eq_mul_inv]
  simpa only [mul_zero, add_zero, Pi.inv_apply] using ((tendsto_ratio.const_mul (16 * C ^ 3)).add
    (((coeff_energy_limit t c).const_mul 3).mul tendsto_slots.inv_tendsto_atTop))

/-- Characteristic convergence at arbitrary simultaneous times, with the
endpoint drift removed at the finite level. -/
theorem coeff_char_limit :
    Tendsto (fun m => projectionChar (coeff t c m)) atTop
      (𝓝 (Complex.exp ((-bridgeVariance t c / 2 : ℝ) : ℂ))) := by
  let C := ∑ i, |c i|
  have h₀ : Tendsto (fun m => 4 * (C * ratio m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_ratio.const_mul C).const_mul 4)
  have h₁ := (Complex.continuous_exp.tendsto _).comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((coeff_energy_limit t c).neg.div_const 2))
  apply h₁.congr_dist
  refine squeeze_zero' (Eventually.of_forall (fun m => dist_nonneg)) ?_ (bound_limit t c C)
  filter_upwards [eventually_gt_atTop 0, h₀.eventually (gt_mem_nhds zero_lt_one)] with m hm hb
  rw [dist_comm, dist_eq_norm]
  exact projectionChar_bound hm _ (coeff_sum t c m) (coeff_bound t c m) (le_of_lt hb)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
