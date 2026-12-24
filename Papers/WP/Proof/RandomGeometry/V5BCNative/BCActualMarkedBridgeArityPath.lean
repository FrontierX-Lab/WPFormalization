import Mathlib.Topology.ContinuousMap.Basic
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeBlockLaw

/-! Continuous interpolation of the arity walk of the original marked word. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- A step's coefficient in the continuous interpolation of the original walk. -/
def actualMarkedArityRamp (x : ℝ) : ℝ := min 1 (max 0 x)

private theorem actualMarkedArityRamp_eq_sub (x : ℝ) :
    actualMarkedArityRamp x = max 0 x - max 0 (x - 1) := by
  unfold actualMarkedArityRamp
  rcases le_total 0 x with hx | hx
  · by_cases h1 : x ≤ 1
    · rw [max_eq_right hx, min_eq_right h1, max_eq_left (by linarith), sub_zero]
    · have h1' : 1 ≤ x := (lt_of_not_ge h1).le
      rw [max_eq_right hx, min_eq_left h1', max_eq_right (by linarith)]
      ring
  · rw [max_eq_left hx, max_eq_left (by linarith : x - 1 ≤ 0)]
    norm_num

private theorem actualMarkedArityRamp_monotone : Monotone actualMarkedArityRamp := by
  intro x y h
  exact min_le_min_left _ (max_le_max_left _ h)

private theorem actualMarkedArityRamp_mem_unit (x : ℝ) : actualMarkedArityRamp x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem actualMarkedArityRamp_sum_range (n : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range n, actualMarkedArityRamp (x - (i : ℝ)) =
      max 0 x - max 0 (x - (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, actualMarkedArityRamp_eq_sub, Nat.cast_succ, sub_sub]
    ring

/-- On the true continuous unit time interval the original step weights
sum exactly to elapsed traversal time before normalization. -/
theorem actualMarkedArityRamp_sum_time (n : ℕ) (t : Icc (0 : ℝ) 1) :
    (∑ i : Fin n, actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - (i : ℝ))) =
      (n : ℝ) * (t : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - i)),
    actualMarkedArityRamp_sum_range]
  rw [max_eq_right (mul_nonneg (Nat.cast_nonneg _) t.2.1)]
  have hT : (n : ℝ) * (t : ℝ) - (n : ℝ) ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    linarith
  rw [max_eq_left hT, sub_zero]

/-- The squared weights of an interpolation increment sum to at most
the elapsed length in the original mesh. -/
theorem actualMarkedArityRamp_sum_sq_increment (n : ℕ) (s t : Icc (0 : ℝ) 1) (hst : s ≤ t) :
    (∑ i : Fin n, (actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - (i : ℝ)) -
      actualMarkedArityRamp ((n : ℝ) * (s : ℝ) - (i : ℝ)))^2) ≤
      (n : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  let w (t : Icc (0 : ℝ) 1) (i : Fin n) :=
    actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - (i : ℝ))
  have hW (i : Fin n) : w s i ≤ w t i := by
    apply actualMarkedArityRamp_monotone
    have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hst' (Nat.cast_nonneg n)) _
  have hT (i : Fin n) : w t i - w s i ≤ 1 :=
    sub_le_iff_le_add.mpr (le_trans (actualMarkedArityRamp_mem_unit _).2
      (le_add_of_nonneg_right (actualMarkedArityRamp_mem_unit _).1))
  calc
    (∑ i : Fin n, (w t i - w s i)^2) ≤ ∑ i : Fin n, (w t i - w s i) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [pow_two, mul_one] using
          mul_le_mul_of_nonneg_left (hT i) (sub_nonneg.mpr (hW i))
    _ = _ := by
      simp only [w, Finset.sum_sub_distrib, actualMarkedArityRamp_sum_time]
      ring

/-- The square-root normalized continuous arity walk of the original
marked word with its original real steps. -/
def actualMarkedWordArityPath {n : ℕ} (x : Fin n → ℕ × ℕ) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t => (Real.sqrt (n : ℝ))⁻¹ *
    ∑ i : Fin n, actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - (i : ℝ)) * (((x i).1 : ℝ) - 1), by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => ?_)
    unfold actualMarkedArityRamp
    fun_prop⟩

/-- The interpolation is Borel measurable on the original countable words. -/
theorem measurable_actualMarkedWordArityPath (n : ℕ) :
    @Measurable (Fin n → ℕ × ℕ) C(Icc (0 : ℝ) 1, ℝ) _ (borel _) actualMarkedWordArityPath :=
  measurable_of_countable _

end WP.V5.Brownian.BC.OrdinaryOffspring
