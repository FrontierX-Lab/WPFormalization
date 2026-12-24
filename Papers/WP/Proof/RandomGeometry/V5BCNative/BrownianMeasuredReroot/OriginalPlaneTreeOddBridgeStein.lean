import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeExchange

/-! A finite exchange identity for linear forms on the original odd bridges.
The first two conditional terms are explicit at every word. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)
local notation "N" => ((2 * m + 1 : ℕ) : ℝ)

def step (w : OddBridge m) (i : Slot) : ℝ := w.sign i

theorem step_abs (w : OddBridge m) (i : Slot) : |w.step i| = 1 := by
  unfold step
  exact_mod_cast w.sign_abs i

theorem step_sq (w : OddBridge m) (i : Slot) : (w.step i) ^ 2 = 1 := by
  rw [← sq_abs, step_abs, one_pow]

theorem step_sum (w : OddBridge m) : ∑ i, w.step i = -1 := by
  simp [step, ← Int.cast_sum, sign_sum]

theorem step_transpose (i j : Slot) (w : OddBridge m) (k : Slot) :
    (transpose i j w).step k = w.step (Equiv.swap i j k) := by
  rw [step, sign_transpose, step]

def projection (a : Slot → ℝ) (w : OddBridge m) : ℝ := ∑ i, a i * w.step i

def energy (a : Slot → ℝ) : ℝ := ∑ i, (a i) ^ 2

def remainder (a : Slot → ℝ) (w : OddBridge m) : ℝ :=
  projection (fun i => a i ^ 2) w + (projection a w) ^ 2

theorem projection_transpose (a : Slot → ℝ) (i j : Slot) (w : OddBridge m) :
    projection a (transpose i j w) - projection a w =
      (a i - a j) * (w.step j - w.step i) := by
  rw [projection, projection, ← Finset.sum_sub_distrib]
  have h (k : Slot) :
      a k * (transpose i j w).step k - a k * w.step k =
        (if k = i then a i * (w.step j - w.step i) else 0) -
          (if k = j then a j * (w.step j - w.step i) else 0) := by
    rw [step_transpose]
    by_cases hi : k = i
    · subst k
      rw [Equiv.swap_apply_left, ite_eq_left rfl]
      split
      · next e => rw [e]; ring
      · ring
    by_cases hj : k = j
    · subst k
      rw [Equiv.swap_apply_right, ite_eq_right hi, ite_eq_left rfl]
      ring
    rw [Equiv.swap_apply_of_ne_of_ne hi hj, ite_eq_right hi, ite_eq_right hj]
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), sub_mul]

private theorem projection_double (a : Slot → ℝ) (ha : ∑ i, a i = 0) (w : OddBridge m)
    (i : Slot) :
    (∑ j, a i * w.step j * (projection a (transpose i j w) - projection a w)) =
      N * a i ^ 2 + a i ^ 2 * w.step i + a i * w.step i * projection a w := by
  have h (j : Slot) :
      a i * w.step j * (projection a (transpose i j w) - projection a w) =
        a i ^ 2 - a i * a j - a i ^ 2 * w.step i * w.step j +
          (a i * w.step i) * (a j * w.step j) := by
    rw [projection_transpose]
    linear_combination (a i ^ 2 - a i * a j) * w.step_sq j
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ha, step_sum, projection]
  ring

theorem projection_quadratic (a : Slot → ℝ) (ha : ∑ i, a i = 0) (w : OddBridge m) :
    (∑ i, ∑ j, a i * w.step j * (projection a (transpose i j w) - projection a w)) =
      N * energy a + remainder a w := by
  simp_rw [projection_double a ha w]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    add_assoc, remainder, energy, projection, projection, sq]

private theorem sum_exchange {G : Type*} [AddCommMonoid G]
    (f : OddBridge m → Slot → Slot → G) :
    (∑ w : OddBridge m, ∑ i, ∑ j, f (transpose i j w) i j) =
      ∑ w : OddBridge m, ∑ i, ∑ j, f w i j := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w i => ∑ j, f w i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w j => f w i j)]
  exact Finset.sum_congr rfl (fun j _ => sum_transpose i j (fun w => f w i j))

theorem projection_stein {G : Type*} [AddCommGroup G] [Module ℝ G]
    (a : Slot → ℝ) (ha : ∑ i, a i = 0) (f : ℝ → G) :
    (∑ w : OddBridge m, ∑ i, ∑ j, (a i * w.step j) •
      (f (projection a (transpose i j w)) - f (projection a w))) =
        N • ∑ w : OddBridge m, projection a w • f (projection a w) := by
  have he := sum_exchange (fun w i _ => (a i * w.step i) • f (projection a w))
  simp only [step_transpose, Equiv.swap_apply_left] at he
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [he, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  simp only [← Finset.sum_smul, ← Finset.mul_sum, step_sum, ← Finset.sum_mul, ha, zero_mul,
    zero_smul, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [projection, ← mul_smul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem projection_second (a : Slot → ℝ) (ha : ∑ i, a i = 0) :
    (∑ w : OddBridge m, (N * energy a + remainder a w)) =
      N * ∑ w : OddBridge m, (projection a w) ^ 2 := by
  have h := projection_stein a ha (fun x => x)
  simp only [smul_eq_mul, projection_quadratic a ha] at h
  simpa only [pow_two] using h

theorem energy_nonneg (a : Slot → ℝ) : 0 ≤ energy a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem remainder_abs (a : Slot → ℝ) (w : OddBridge m) :
    |remainder a w| ≤ energy a + (projection a w) ^ 2 := by
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (sq_nonneg (projection a w))]
  apply add_le_add_left
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, step_abs, energy])

local notation "M" => (Fintype.card (OddBridge m) : ℝ)

theorem projection_second_le (hm : 0 < m) (a : Slot → ℝ) (ha : ∑ i, a i = 0) :
    ∑ w : OddBridge m, (projection a w) ^ 2 ≤ 2 * M * energy a := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => (le_abs_self _).trans (remainder_abs a (w : OddBridge m)))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have he := projection_second a ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  have hn : 3 ≤ N := by exact_mod_cast (show 3 ≤ 2 * m + 1 by omega)
  apply le_of_mul_le_mul_left _ (show 0 < N - 1 by linarith)
  have hb := mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (OddBridge m))) (energy_nonneg a))
  linarith only [he, h, hb]

theorem remainder_total (hm : 0 < m) (a : Slot → ℝ) (ha : ∑ i, a i = 0) :
    ∑ w : OddBridge m, |remainder a w| ≤ 3 * M * energy a := by
  apply (Finset.sum_le_sum fun w _ => remainder_abs a w).trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith only [projection_second_le hm a ha]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
