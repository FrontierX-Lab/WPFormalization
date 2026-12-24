import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCFiniteBridgeCycleLemma
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact vertex and mesh-minimum readouts of the original finite arity walk. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1

/-- The arity partial sum at a traversal vertex of the original word. -/
def actualMarkedBridgeArityPartialSum {n : ℕ} (x : Fin n → ℕ × ℕ) (m : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < m then ((x i).1 : ℝ) - 1 else 0

/-- The original normalized height at a traversal vertex. -/
def actualMarkedBridgeArityGridHeight {n : ℕ} (x : Fin n → ℕ × ℕ) (m : ℕ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * actualMarkedBridgeArityPartialSum x m

/-- The true unit-time position of an original traversal vertex. -/
def actualMarkedBridgeArityGridTime {n m : ℕ} (hm : m ≤ n) : ArityTime :=
  ⟨(m : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (div_le_iff₀ hn').mpr (by simpa only [one_mul] using (Nat.cast_le.mpr hm))⟩

private theorem ramp_nat_add {m i : ℕ} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    actualMarkedArityRamp ((m : ℝ) + θ - i) =
      (1 - θ) * (if i < m then 1 else 0) + θ * (if i < m + 1 then 1 else 0) := by
  by_cases hm : i < m
  · have hNext : i < m + 1 := by omega
    have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
    have h' : 1 ≤ (m : ℝ) + θ - i := by linarith
    simp [actualMarkedArityRamp, hm, hNext, max_eq_right (zero_le_one.trans h'), min_eq_left h']
  · by_cases he : i = m
    · subst i
      rw [show (m : ℝ) + θ - m = θ by ring, actualMarkedArityRamp, max_eq_right hθ₀,
        min_eq_right hθ₁]
      simp
    · have hi : m + 1 ≤ i := by omega
      have h : (m : ℝ) + 1 ≤ i := by exact_mod_cast hi
      have h' : (m : ℝ) + θ - i ≤ 0 := by linarith
      simp [actualMarkedArityRamp, hm, not_lt.mpr hi, max_eq_left h']

/-- At a true traversal vertex, the continuous interpolation reads the exact original prefix. -/
theorem actualMarkedWordArityPath_grid {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (x : Fin n → ℕ × ℕ) :
    actualMarkedWordArityPath x (actualMarkedBridgeArityGridTime hm) =
      actualMarkedBridgeArityGridHeight x m := by
  have hN : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  change (Real.sqrt (n : ℝ))⁻¹ *
      (∑ i : Fin n, actualMarkedArityRamp ((n : ℝ) * ((m : ℝ) / n) - (i : ℝ)) *
        (((x i).1 : ℝ) - 1)) = _
  rw [show (n : ℝ) * ((m : ℝ) / n) = m by field_simp [hN]]
  unfold actualMarkedBridgeArityGridHeight actualMarkedBridgeArityPartialSum
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh := ramp_nat_add (m := m) (i := i.val) (θ := 0) le_rfl zero_le_one
  simp only [add_zero, sub_zero, one_mul, zero_mul] at hh
  rw [hh]
  split <;> simp

/-- Between neighboring vertices, the original walk is their linear interpolation. -/
theorem actualMarkedWordArityPath_between_grids {n m : ℕ} (x : Fin n → ℕ × ℕ)
    (t : ArityTime) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (h : (n : ℝ) * (t : ℝ) = (m : ℝ) + θ) :
    actualMarkedWordArityPath x t =
      (1 - θ) * actualMarkedBridgeArityGridHeight x m +
        θ * actualMarkedBridgeArityGridHeight x (m + 1) := by
  change (Real.sqrt (n : ℝ))⁻¹ *
      (∑ i : Fin n, actualMarkedArityRamp ((n : ℝ) * (t : ℝ) - (i : ℝ)) *
        (((x i).1 : ℝ) - 1)) = _
  rw [h]
  simp_rw [ramp_nat_add hθ₀ hθ₁, add_mul, mul_assoc]
  have ht (j : ℕ) (i : Fin n) :
      (if i.val < j then (1 : ℝ) else 0) * (((x i).1 : ℝ) - 1) =
        if i.val < j then ((x i).1 : ℝ) - 1 else 0 := by
    split <;> simp_all
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum,
    actualMarkedBridgeArityGridHeight, actualMarkedBridgeArityPartialSum]
  ring

/-- A bound valid at all original vertices also bounds the intervening continuous path. -/
theorem actualMarkedWordArityPath_lower_of_grid_lower {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℕ × ℕ) {a : ℝ} (hLow : ∀ m ≤ n, a ≤ actualMarkedBridgeArityGridHeight x m)
    (t : ArityTime) : a ≤ actualMarkedWordArityPath x t := by
  let u := (n : ℝ) * (t : ℝ)
  let m := ⌊u⌋₊
  have hu₀ : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hu₁ : u ≤ n := by dsimp [u]; simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
  have hmle : (m : ℝ) ≤ u := Nat.floor_le hu₀
  have hmlt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hmn : m ≤ n := by exact_mod_cast hmle.trans hu₁
  by_cases hm : m = n
  · have hEq : u = (n : ℝ) := le_antisymm hu₁ (hm ▸ hmle)
    have hTime : t = actualMarkedBridgeArityGridTime (n := n) (m := n) le_rfl := by
      apply Subtype.ext
      change (t : ℝ) = (n : ℝ) / n
      exact (eq_div_iff (Nat.cast_pos.mpr hn).ne').2 (by simpa [u, mul_comm] using hEq)
    rw [hTime, actualMarkedWordArityPath_grid hn le_rfl]
    exact hLow n le_rfl
  · have hm1 : m + 1 ≤ n := by omega
    let θ := u - (m : ℝ)
    have hθ₀ : 0 ≤ θ := sub_nonneg.mpr hmle
    have hθ₁ : θ ≤ 1 := by dsimp [θ]; linarith
    have h : (n : ℝ) * (t : ℝ) = (m : ℝ) + θ := by dsimp [u, θ]; ring
    rw [actualMarkedWordArityPath_between_grids x t hθ₀ hθ₁ h]
    calc
      a = (1 - θ) * a + θ * a := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hLow m hmn) (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left (hLow (m + 1) hm1) hθ₀)


/-- Integer vertex sums used by the original cyclic rotation. -/
def actualMarkedBridgeIntegerArityPartialSum {n : ℕ} (x : Fin n → ℕ × ℕ) (m : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < m then (actualBCMarkedOffspringStep (x i)).1 else 0

theorem actualMarkedBridgeIntegerArityPartialSum_cast {n : ℕ}
    (x : Fin n → ℕ × ℕ) (m : ℕ) :
    (actualMarkedBridgeIntegerArityPartialSum x m : ℝ) = actualMarkedBridgeArityPartialSum x m := by
  unfold actualMarkedBridgeIntegerArityPartialSum actualMarkedBridgeArityPartialSum
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [actualBCMarkedOffspringStep]

/-- The actual cycle-lemma root is an approximate continuous arity minimizer.
The only additional possible decrease is the terminal step of the original bridge. -/
theorem actualMarkedWordArityPath_goodRotation_approximateMinimum {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℕ × ℕ) (hEnd : (actualMarkedWordSum x).1 = -1) (k : Fin n)
    (hk : ∀ j, 0 ≤ WP.V5.Brownian.BC.bridgeCyclicPrefix
      (fun i => actualMarkedBridgeIntegerArityPartialSum x i.val) k j)
    (t : ArityTime) :
    actualMarkedWordArityPath x (actualMarkedBridgeArityGridTime k.isLt.le) ≤
      actualMarkedWordArityPath x t + (Real.sqrt (n : ℝ))⁻¹ := by
  have hMin := ((WP.V5.Brownian.BC.bridgeCyclicPrefix_nonneg_iff_firstMinimum
    (fun i => actualMarkedBridgeIntegerArityPartialSum x i.val) k).mp hk).1
  have hN : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hTerm : actualMarkedBridgeIntegerArityPartialSum x n = -1 := by
    unfold actualMarkedBridgeIntegerArityPartialSum
    simp only [Fin.isLt, ite_true]
    simpa only [actualMarkedWordSum, Prod.fst_sum] using hEnd
  have hZero : actualMarkedBridgeIntegerArityPartialSum x 0 = 0 := by
    simp [actualMarkedBridgeIntegerArityPartialSum]
  have hLow (m : ℕ) (hm : m ≤ n) :
      actualMarkedBridgeArityGridHeight x k.val - (Real.sqrt (n : ℝ))⁻¹ ≤
        actualMarkedBridgeArityGridHeight x m := by
    have hI : actualMarkedBridgeIntegerArityPartialSum x k.val - 1 ≤
        actualMarkedBridgeIntegerArityPartialSum x m := by
      by_cases he : m = n
      · have hz := hMin ⟨0, hn⟩
        change actualMarkedBridgeIntegerArityPartialSum x k.val ≤
          actualMarkedBridgeIntegerArityPartialSum x 0 at hz
        rw [hZero] at hz
        rw [he, hTerm]
        omega
      · have hj := hMin ⟨m, lt_of_le_of_ne hm he⟩
        change actualMarkedBridgeIntegerArityPartialSum x k.val ≤
          actualMarkedBridgeIntegerArityPartialSum x m at hj
        omega
    have hR : (actualMarkedBridgeIntegerArityPartialSum x k.val : ℝ) - 1 ≤
        (actualMarkedBridgeIntegerArityPartialSum x m : ℝ) := by exact_mod_cast hI
    rw [actualMarkedBridgeIntegerArityPartialSum_cast,
      actualMarkedBridgeIntegerArityPartialSum_cast] at hR
    unfold actualMarkedBridgeArityGridHeight
    simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left hR hN
  have h := actualMarkedWordArityPath_lower_of_grid_lower hn x hLow t
  rw [actualMarkedWordArityPath_grid hn k.isLt.le]
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
