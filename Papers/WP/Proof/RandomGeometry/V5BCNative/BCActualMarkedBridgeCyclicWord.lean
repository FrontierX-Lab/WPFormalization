import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeCycleRootedLimit

/-! The original cyclic word and its exact interpolated grid heights. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev Word (n : ℕ) := Fin n → ℕ × ℕ
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩

/-- Move the start of the actual finite marked word by the chosen original proper index. -/
def actualMarkedBridgeRotateWord {n : ℕ} (k : Fin n) (x : Word n) : Word n :=
  fun j => x (k + j)

theorem actualMarkedBridgeRotateWord_sum {n : ℕ} (k : Fin n) (x : Word n) :
    actualMarkedWordSum (actualMarkedBridgeRotateWord k x) = actualMarkedWordSum x := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  change (∑ j : Fin n, actualBCMarkedOffspringStep (x (k + j))) = _
  exact Equiv.sum_comp (Equiv.addLeft k) (fun j => actualBCMarkedOffspringStep (x j))

private def extendStep {n : ℕ} (x : Word n) (j : ℕ) : ℤ :=
  if h : j < n then (actualBCMarkedOffspringStep (x ⟨j, h⟩)).1 else 0

private theorem partialSum_range {n m : ℕ} (x : Word n) (hm : m ≤ n) :
    actualMarkedBridgeIntegerArityPartialSum x m = ∑ j ∈ Finset.range m, extendStep x j := by
  unfold actualMarkedBridgeIntegerArityPartialSum
  have h (i : Fin n) : extendStep x i.val = (actualBCMarkedOffspringStep (x i)).1 := by
    simp [extendStep, i.isLt]
  simp_rw [← h]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < m then extendStep x j else 0) n]
  symm
  calc
    _ = ∑ j ∈ Finset.range m, if j < m then extendStep x j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (Finset.mem_range.mp hj)]
    _ = _ := Finset.sum_subset (Finset.range_mono hm) (by
      intro j _ hj
      rw [ite_eq_right (fun h => hj (Finset.mem_range.mpr h))])

private theorem partialSum_terminal {n : ℕ} (x : Word n) :
    actualMarkedBridgeIntegerArityPartialSum x n = (actualMarkedWordSum x).1 := by
  unfold actualMarkedBridgeIntegerArityPartialSum
  simp only [Fin.isLt, ite_true]
  simp only [actualMarkedWordSum, Prod.fst_sum]

/-- The true integer prefix of the rotated marked word reads the original cyclic prefix. -/
theorem actualMarkedBridgeRotateWord_prefix {n : ℕ} (k m : Fin n) (x : Word n)
    (hEnd : (actualMarkedWordSum x).1 = -1) :
    actualMarkedBridgeIntegerArityPartialSum (actualMarkedBridgeRotateWord k x) m.val =
      bridgeCyclicPrefix (fun i => actualMarkedBridgeIntegerArityPartialSum x i.val) k (k + m) := by
  have hEnd' : ∑ j ∈ Finset.range n, extendStep x j = -1 :=
    (partialSum_range x le_rfl).symm.trans ((partialSum_terminal x).trans hEnd)
  have h := bridgeCyclicPrefix_eq_rotated_sum (extendStep x) hEnd' k m
  change bridgeCyclicPrefix (fun i => ∑ j ∈ Finset.range i.val, extendStep x j) k (k + m) =
    _ at h
  simp_rw [← fun i : Fin n => partialSum_range x i.isLt.le] at h
  rw [h, partialSum_range _ m.isLt.le]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := (Finset.mem_range.mp hj).trans m.isLt
  have hmod : (k.val + j) % n < n := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
  simp [extendStep, hjn, hmod, actualMarkedBridgeRotateWord, Fin.add_def]

private theorem centered_grid {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (x : Word n)
    (hEnd : (actualMarkedWordSum x).1 = -1) :
    actualArityBridgeEndpointCentered (actualMarkedWordArityPath x)
      (actualMarkedBridgeArityGridTime hm) =
        (Real.sqrt (n : ℝ))⁻¹ *
          ((actualMarkedBridgeIntegerArityPartialSum x m : ℝ) + (m : ℝ) / n) := by
  have ht : t₁ = actualMarkedBridgeArityGridTime (n := n) (m := n) le_rfl := by
    apply Subtype.ext
    change 1 = (n : ℝ) / n
    exact (div_self (Nat.cast_ne_zero.2 hn.ne')).symm
  let X := actualMarkedWordArityPath x
  change X (actualMarkedBridgeArityGridTime hm) -
    ((1 - (m : ℝ) / n) * X actualMarkedArityTimeZero + (m : ℝ) / n * X t₁) = _
  rw [actualMarkedWordArityPath_zero, ht, actualMarkedWordArityPath_grid hn hm,
    actualMarkedWordArityPath_grid hn le_rfl]
  simp only [actualMarkedBridgeArityGridHeight, ← actualMarkedBridgeIntegerArityPartialSum_cast,
    partialSum_terminal, hEnd, Int.cast_neg, Int.cast_one]
  ring

/-- At every proper mesh vertex, the actual circular path shift agrees with the original
cyclic word interpolation after the same exact terminal slope has been removed. -/
theorem actualMarkedBridgeRotateWord_circular_grid {n : ℕ} (k m : Fin n) (x : Word n)
    (hEnd : (actualMarkedWordSum x).1 = -1) :
    actualArityBridgeCircularRotation (actualMarkedWordArityPath x)
      (actualMarkedBridgeArityGridTime k.isLt.le : ℝ) (actualMarkedBridgeArityGridTime m.isLt.le) =
    actualArityBridgeEndpointCentered (actualMarkedWordArityPath (actualMarkedBridgeRotateWord k x))
      (actualMarkedBridgeArityGridTime m.isLt.le) := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  let j := k + m
  have hj : j.val = (k.val + m.val) % n := rfl
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hSmall : k.val + m.val < 2 * n := by have := k.isLt; have := m.isLt; omega
  let X := actualMarkedWordArityPath x
  let q (i : Fin n) := (((i.val : ℝ) / (n : ℝ)) : Circle)
  have hSum : q k + q m = q j := by
    change (((k.val : ℝ) / (n : ℝ)) : Circle) +
      (((m.val : ℝ) / (n : ℝ)) : Circle) = (((j.val : ℝ) / (n : ℝ)) : Circle)
    rw [← AddCircle.coe_add]
    by_cases h : k.val + m.val < n
    · rw [hj, Nat.mod_eq_of_lt h, Nat.cast_add, add_div]
    · have hj' : j.val = k.val + m.val - n := by
        rw [hj, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have he : (k.val : ℝ) / n + (m.val : ℝ) / n = (j.val : ℝ) / n + 1 := by
        have hc : (k.val : ℝ) + (m.val : ℝ) = (j.val : ℝ) + n := by exact_mod_cast (by omega :
          k.val + m.val = j.val + n)
        field_simp [hN]
        linarith
      rw [he, AddCircle.coe_add_period]
  change actualArityBridgePeriodic X (q k + q m) - actualArityBridgePeriodic X (q k) = _
  rw [hSum, show q j = (actualMarkedBridgeArityGridTime j.isLt.le : ℝ) from rfl,
    show q k = (actualMarkedBridgeArityGridTime k.isLt.le : ℝ) from rfl,
    actualArityBridgePeriodic_apply, actualArityBridgePeriodic_apply,
    centered_grid hn j.isLt.le x hEnd, centered_grid hn k.isLt.le x hEnd,
    centered_grid hn m.isLt.le (actualMarkedBridgeRotateWord k x)
      ((congrArg Prod.fst (actualMarkedBridgeRotateWord_sum k x)).trans hEnd),
    actualMarkedBridgeRotateWord_prefix k m x hEnd]
  by_cases h : k.val + m.val < n
  · have hj' : j.val = k.val + m.val := hj.trans (Nat.mod_eq_of_lt h)
    have hkj : k ≤ k + m := by change k.val ≤ j.val; omega
    rw [bridgeCyclicPrefix, ite_eq_left hkj, Int.cast_sub, hj', Nat.cast_add]
    ring
  · have hj' : j.val = k.val + m.val - n := by
      rw [hj, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hkj : ¬ k ≤ k + m := by change ¬ k.val ≤ j.val; have := m.isLt; omega
    have hC : (j.val : ℝ) + n = (k.val : ℝ) + (m.val : ℝ) := by exact_mod_cast (by omega :
      j.val + n = k.val + m.val)
    rw [bridgeCyclicPrefix, ite_eq_right hkj, Int.cast_sub, Int.cast_sub, Int.cast_one]
    have hQ : (j.val : ℝ) / n = (k.val : ℝ) / n + (m.val : ℝ) / n - 1 := by
      field_simp [hN]
      linarith
    rw [hQ]
    ring

end WP.V5.Brownian.BC.OrdinaryOffspring
