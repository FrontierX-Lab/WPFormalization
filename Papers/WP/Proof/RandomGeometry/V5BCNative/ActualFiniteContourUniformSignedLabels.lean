import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualSignedLabelSpliceClocks

/-! The two original signed paths read at the same real unit time differ
by only the removed visit count times the true local signed jump. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common HeadBlob CyclicReroot WP.V5.Brownian.BC.Geometry

private def readVisitLabels (L : List ℝ) (j : ℕ) : ℝ := L[j]?.getD 0

private theorem readVisitLabels_chain_le (L : List ℝ) (K : ℝ)
    (hL : L.IsChain (fun x y => |x - y| ≤ K)) (i j : ℕ) (hij : i ≤ j) (hj : j < L.length) :
    |readVisitLabels L i - readVisitLabels L j| ≤ ((j - i : ℕ) : ℝ) * K := by
  induction j, hij using Nat.le_induction with
  | base => simp [readVisitLabels]
  | succ j hij ih =>
    have hJ : j < L.length := by omega
    have hNext := (List.isChain_iff_getElem.mp hL) j hj
    have hNext' : |readVisitLabels L j - readVisitLabels L (j + 1)| ≤ K := by
      simpa only [readVisitLabels,List.getElem?_eq_getElem hJ,List.getElem?_eq_getElem hj,
        Option.getD_some] using hNext
    have hN : j + 1 - i = j - i + 1 := by omega
    calc
      _ ≤ |readVisitLabels L i - readVisitLabels L j| +
          |readVisitLabels L j - readVisitLabels L (j + 1)| := abs_sub_le ..
      _ ≤ ((j - i : ℕ) : ℝ) * K + K := add_le_add (ih hJ) hNext'
      _ = _ := by rw [hN,Nat.cast_add,Nat.cast_one]; ring

private theorem readVisitLabels_splice_index (before block after : List ℝ) (v : ℝ)
    (hHead : block.head? = some v) (hLast : block.getLast? = some v)
    (hLen : 2 ≤ block.length) (j : ℕ) :
    let m := block.length - 2
    let k := if j ≤ before.length then j else j + m
    (before ++ [v,v] ++ after)[j]? = (before ++ block ++ after)[k]? := by
  intro m k
  have hLen' : (before ++ block).length = (before ++ [v,v]).length + m := by
    simp only [m,List.length_append,List.length_cons,List.length_nil]
    omega
  by_cases hBefore : j < before.length
  · have hk : k = j := ite_eq_left hBefore.le
    simp only [hk,List.getElem?_append,List.length_append,List.length_cons,List.length_nil]
    rw [ite_eq_left (by omega : j < before.length + (0 + 1 + 1)),
      ite_eq_left (by omega : j < before.length + block.length),
      ite_eq_left hBefore,ite_eq_left hBefore]
  · by_cases hPost : before.length + 2 ≤ j
    · have hk : k = j + m := ite_eq_right (by omega)
      rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by rw [hLen',hk]; simp; omega)]
      rw [hLen',hk,Nat.add_sub_add_right]
    · have hj : j = before.length ∨ j = before.length + 1 := by omega
      have hs : j < (before ++ [v,v]).length := by simp; omega
      have hb : before.length ≤ j := by omega
      rcases hj with hEq | hEq
      · have hk : k = j := ite_eq_left (by omega)
        have ht : k < (before ++ block).length := by rw [hk,hLen']; omega
        have hp : before.length ≤ k := hk.symm ▸ hb
        rw [List.getElem?_append_left hs,List.getElem?_append_left ht,
          List.getElem?_append_right hb,List.getElem?_append_right hp,hk,hEq,Nat.sub_self]
        change some v = block[0]?
        rw [← List.head?_eq_getElem?,hHead]
      · have hk : k = j + m := ite_eq_right (by omega)
        have ht : k < (before ++ block).length := by rw [hk,hLen']; omega
        have hp : before.length ≤ k := by rw [hk]; omega
        rw [List.getElem?_append_left hs,List.getElem?_append_left ht,
          List.getElem?_append_right hb,List.getElem?_append_right hp,hk,hEq,
          show before.length + 1 - before.length = 1 by omega,
          show before.length + 1 + m - before.length = block.length - 1 by dsimp [m]; omega,
          ← List.getLast?_eq_getElem?]
        exact hLast.symm

/-- A literal splice replaces a nonempty excursion away from one edge by
its two attaching visits. The bound uses the long list's actual adjacent jumps. -/
theorem original_signed_label_splice_absolute_bound (before block after : List ℝ) (v K : ℝ)
    (hHead : block.head? = some v) (hLast : block.getLast? = some v) (hLen : 2 ≤ block.length)
    (hK : 0 ≤ K) (hJump : (before ++ block ++ after).IsChain (fun x y => |x - y| ≤ K))
    (s : I) :
    let L := before ++ block ++ after
    let J := before ++ [v,v] ++ after
    |L[originalSignedLabelVisitIndex L.length s]?.getD 0 -
      J[originalSignedLabelVisitIndex J.length s]?.getD 0| ≤
        ((block.length - 2 : ℕ) : ℝ) * K := by
  intro L J
  let m := block.length - 2
  let i := originalSignedLabelVisitIndex L.length s
  let j := originalSignedLabelVisitIndex J.length s
  let k := if j ≤ before.length then j else j + m
  have hLenJ : 0 < J.length := by simp [J]
  have hLength : L.length = J.length + m := by
    simp only [L,J,m,List.length_append,List.length_cons,List.length_nil]
    omega
  have hj : j < J.length := originalSignedLabelVisitIndex_lt J.length hLenJ s
  have hk1 : j ≤ k := by dsimp only [k]; split <;> omega
  have hk2 : k ≤ j + m := by dsimp only [k]; split <;> omega
  have hk : k < L.length := by omega
  have hiBounds : j ≤ i ∧ i ≤ j + m := by
    change _ ≤ originalSignedLabelVisitIndex L.length s ∧
      originalSignedLabelVisitIndex L.length s ≤ _
    rw [hLength]
    exact original_signed_label_visit_index_difference J.length m s
  have hi : i < L.length := by omega
  have hRead : readVisitLabels J j = readVisitLabels L k :=
    congrArg (fun a : Option ℝ => a.getD 0) (readVisitLabels_splice_index before block after v
      hHead hLast hLen j)
  change |readVisitLabels L i - readVisitLabels J j| ≤ _
  rw [hRead]
  rcases le_total i k with hik | hki
  · exact (readVisitLabels_chain_le L K hJump i k hik hk).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - i ≤ m)) hK)
  · rw [abs_sub_comm]
    exact (readVisitLabels_chain_le L K hJump k i hki hi).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i - k ≤ m)) hK)

/-- Every retained label is read from one exact original visit. Its raw
absolute value is bounded by the number of original visits times the jump limit. -/
theorem original_signed_label_splice_short_absolute_bound (before block after : List ℝ)
    (v K : ℝ) (hHead : block.head? = some v) (hLast : block.getLast? = some v)
    (hLen : 2 ≤ block.length) (hK : 0 ≤ K)
    (hZero : (before ++ block ++ after).head? = some 0)
    (hJump : (before ++ block ++ after).IsChain (fun x y => |x - y| ≤ K)) (s : I) :
    let L := before ++ block ++ after
    let J := before ++ [v,v] ++ after
    |J[originalSignedLabelVisitIndex J.length s]?.getD 0| ≤ (L.length : ℝ) * K := by
  intro L J
  let j := originalSignedLabelVisitIndex J.length s
  let m := block.length - 2
  let k := if j ≤ before.length then j else j + m
  have hLenJ : 0 < J.length := by simp [J]
  have hLength : L.length = J.length + m := by
    simp only [L,J,m,List.length_append,List.length_cons,List.length_nil]
    omega
  have hj : j < J.length := originalSignedLabelVisitIndex_lt J.length hLenJ s
  have hk2 : k ≤ j + m := by dsimp only [k]; split <;> omega
  have hk : k < L.length := by omega
  have hRead : readVisitLabels J j = readVisitLabels L k :=
    congrArg (fun a : Option ℝ => a.getD 0) (readVisitLabels_splice_index before block after v
      hHead hLast hLen j)
  have h0 : readVisitLabels L 0 = 0 := by
    unfold readVisitLabels
    rw [← List.head?_eq_getElem?,hZero]
    rfl
  change |readVisitLabels J j| ≤ _
  rw [hRead,← sub_zero (readVisitLabels L k),← h0,abs_sub_comm]
  exact (readVisitLabels_chain_le L K hJump 0 k (Nat.zero_le _) hk).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - 0 ≤ L.length)) hK)

end WP.V5.Brownian.BC
