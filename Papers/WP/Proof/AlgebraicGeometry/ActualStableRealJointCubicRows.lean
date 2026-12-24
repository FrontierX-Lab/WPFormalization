import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPrimitive

/-! Integer string, dilaton and insertion rows for actual genus-three discrepancies. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External.TopPairing (insertionCoeff)

abbrev Term := ℤ × List ℕ × ℕ

variable (P : PsiTheory)

def scaled (d : List ℕ) (m : ℕ) : ℝ := m.factorial * mixedGap P 3 d m

def readTerms (L : List Term) : ℝ :=
  (L.map fun t => (t.1 : ℝ) * scaled P t.2.1 t.2.2).sum

def weightAt (n k i : ℕ) : ℤ := (-1 : ℤ) ^ i * (n.choose k : ℤ)

def insertions (d : List ℕ) (m a : ℕ) : List Term :=
  (List.range m).map fun i => (weightAt m (i+1) i, (i+a) :: d, m - (i+1))

def lowerings (d : List ℕ) (m : ℕ) : List Term :=
  ((List.range d.length).filter (fun j => d[j]! != 0)).map fun j =>
    (1, d.set j (d[j]! - 1), m)

def steps (d : List ℕ) (n : ℕ) : List Term :=
  (List.range (n+1)).map fun i => (weightAt n i i, (i+2) :: d, n-i)

theorem weight_factorial {n k : ℕ} (h : k ≤ n) (i : ℕ) :
    (weightAt n k i : ℝ) * ((n-k).factorial : ℝ) =
      (n.factorial : ℝ) * ((-1 : ℝ) ^ (i+2) / (k.factorial : ℝ)) := by
  have he : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [weightAt,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    pow_add, ← he]
  field_simp

theorem read_insertions (d : List ℕ) (m a : ℕ) :
    readTerms P (insertions d m a) =
      (m.factorial : ℝ) * ∑ i : Fin m, insertionCoeff i.val *
        mixedGap P 3 ((i.val+a) :: d) (m-(i.val+1)) := by
  rw [readTerms,insertions,List.map_map,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,scaled,← mul_assoc]
  rw [weight_factorial (Nat.succ_le_of_lt i.isLt)]
  rfl

theorem read_lowerings (d : List ℕ) (m : ℕ) :
    readTerms P (lowerings d m) =
      (m.factorial : ℝ) * ∑ j ∈ Finset.range d.length,
        if d[j]! = 0 then 0 else mixedGap P 3 (d.set j (d[j]! - 1)) m := by
  rw [readTerms, lowerings,List.map_map,
    ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : d[j]! = 0 <;> simp [h,scaled]

theorem string_row (d : List ℕ) (m : ℕ) :
    scaled P (0 :: d) m = readTerms P (lowerings d m ++ insertions d m 1) := by
  rw [readTerms, List.map_append,List.sum_append]
  change scaled P (0 :: d) m = readTerms P (lowerings d m) + readTerms P (insertions d m 1)
  rw [read_lowerings,read_insertions,scaled,mixed_string P 3 d m (by unfold Stable; omega),mul_add]

theorem dilaton_row (d : List ℕ) (m : ℕ) :
    scaled P (1 :: d) m =
      readTerms P (((4+d.length : ℕ), d, m) :: insertions d m 2) := by
  rw [readTerms,List.map_cons,List.sum_cons]
  change scaled P (1 :: d) m = (((4+d.length : ℕ) : ℤ) : ℝ) * scaled P d m +
    readTerms P (insertions d m 2)
  rw [read_insertions,scaled,scaled,mixed_dilaton P 3 d m (by unfold Stable; omega),mul_add]
  push_cast
  ring

theorem step_row (d : List ℕ) (n : ℕ) :
    scaled P d (n+1) = readTerms P (steps d n) := by
  rw [readTerms,steps,List.map_map,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_range,scaled,Nat.factorial_succ,Nat.cast_mul,
    mul_comm ((n+1 : ℕ) : ℝ),mul_assoc,mixed_step,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  simp only [Function.comp_apply,scaled, Nat.add_sub_add_right, ← mul_assoc]
  rw [weight_factorial h, insertionCoeff,Nat.factorial_succ,Nat.cast_mul]
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
