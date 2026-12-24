import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityPathSplit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockLaw

/-! Read original traversal path values at the grid times of the actual word blocks. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

/-- The traversal index just before this original consecutive block. -/
def actualMarkedBridgeBlockStart {r : ℕ} (l : Fin r → ℕ) (j : Fin r) : ℕ :=
  ∑ b ∈ Finset.Iio j, l b

private theorem blockStart_eq_cast {r : ℕ} (l : Fin r → ℕ) (j : Fin r) :
    actualMarkedBridgeBlockStart l j = ∑ i : Fin j, l (Fin.castLE j.isLt.le i) := by
  classical
  unfold actualMarkedBridgeBlockStart
  symm
  apply Finset.sum_bij (fun i (_ : i ∈ Finset.univ) => Fin.castLE j.isLt.le i)
  · intro i _
    exact Finset.mem_Iio.mpr i.isLt
  · intro i _ b _ h
    exact Fin.ext (congrArg (fun v : Fin r => v.val) h)
  · intro b hb
    have hb' : b < j := Finset.mem_Iio.mp hb
    exact ⟨⟨b.val, hb'⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    rfl

/-- The original block partition retains each literal original traversal index. -/
theorem actualMarkedBridgeBlockIndex {r : ℕ} (l : Fin r → ℕ)
    (j : Fin r) (i : Fin (l j)) :
    ((finSigmaFinEquiv ⟨j, i⟩ : Fin (∑ b, l b)) : ℕ) =
      actualMarkedBridgeBlockStart l j + i.val := by
  rw [finSigmaFinEquiv_apply, blockStart_eq_cast]

private theorem start_add_length_le {r : ℕ} (l : Fin r → ℕ) {a b : Fin r} (hab : a < b) :
    actualMarkedBridgeBlockStart l a + l a ≤ actualMarkedBridgeBlockStart l b := by
  classical
  unfold actualMarkedBridgeBlockStart
  have ha : a ∉ Finset.Iio a := by simp
  rw [add_comm, ← Finset.sum_insert ha]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact Finset.mem_Iio.mpr hab
  · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hj).trans hab)

private theorem start_monotone {r : ℕ} (l : Fin r → ℕ) :
    Monotone (actualMarkedBridgeBlockStart l) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (fun j hj =>
    Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hj).trans_le hab))

private theorem blockStart_le {r : ℕ} (l : Fin r → ℕ) (j : Fin r) :
    actualMarkedBridgeBlockStart l j ≤ ∑ b, l b :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Time before an original block on a traversal of length at least its prefix length. -/
def actualMarkedBridgeBlockTime {r : ℕ} (l : Fin r → ℕ) (n : ℕ)
    (hLength : (∑ b, l b) ≤ n) (j : Fin r) : ArityTime :=
  ⟨(actualMarkedBridgeBlockStart l j : ℝ) / (n : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    by
      by_cases hn : n = 0
      · simp [hn]
      · have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        exact (div_le_iff₀ hnR).mpr (by
          rw [one_mul]
          exact_mod_cast (blockStart_le l j).trans hLength)⟩

/-- At an original block boundary, exactly the preceding original steps are included. -/
theorem actualMarkedWordArityPath_at_blockStart {r : ℕ} (l : Fin r → ℕ)
    (x : Fin (∑ b, l b) → ℕ × ℕ) (hM : 0 < ∑ b, l b) (j : Fin r) :
    actualMarkedWordArityPath x (actualMarkedBridgeBlockTime l (∑ b, l b) le_rfl j) =
      (Real.sqrt ((∑ b, l b : ℕ) : ℝ))⁻¹ *
        ∑ b ∈ Finset.Iio j, ∑ i : Fin (l b),
          (((actualMarkedWordMultiblockPartition l x b i).1 : ℝ) - 1) := by
  classical
  let m := ∑ b, l b
  let t := actualMarkedBridgeBlockTime l m le_rfl j
  let f (v : Fin m) :=
    actualMarkedArityRamp ((m : ℝ) * (t : ℝ) - (v : ℝ)) * (((x v).1 : ℝ) - 1)
  have hM' : 0 < (m : ℝ) := by exact_mod_cast hM
  have hT : (m : ℝ) * (t : ℝ) = (actualMarkedBridgeBlockStart l j : ℝ) := by
    change (m : ℝ) * ((actualMarkedBridgeBlockStart l j : ℝ) / (m : ℝ)) = _
    field_simp [hM'.ne']
  have hramp (b : Fin r) (i : Fin (l b)) :
      actualMarkedArityRamp ((m : ℝ) * (t : ℝ) - (finSigmaFinEquiv ⟨b, i⟩ : Fin m).val) =
        if b < j then 1 else 0 := by
    rw [hT, actualMarkedBridgeBlockIndex l]
    by_cases hb : b < j
    · have hi : actualMarkedBridgeBlockStart l b + i.val + 1 ≤ actualMarkedBridgeBlockStart l j :=
        (by omega : actualMarkedBridgeBlockStart l b + i.val + 1 ≤
          actualMarkedBridgeBlockStart l b + l b).trans (start_add_length_le l hb)
      have hI : 1 ≤ (actualMarkedBridgeBlockStart l j : ℝ) -
          ((actualMarkedBridgeBlockStart l b + i.val : ℕ) : ℝ) := by
        have h : ((actualMarkedBridgeBlockStart l b + i.val : ℕ) : ℝ) + 1 ≤
            (actualMarkedBridgeBlockStart l j : ℝ) := by exact_mod_cast hi
        linarith
      simp only [hb, ite_true]
      rw [actualMarkedArityRamp, max_eq_right (zero_le_one.trans hI), min_eq_left hI]
    · have hI : (actualMarkedBridgeBlockStart l j : ℝ) -
          ((actualMarkedBridgeBlockStart l b + i.val : ℕ) : ℝ) ≤ 0 := by
        have h : actualMarkedBridgeBlockStart l j ≤ actualMarkedBridgeBlockStart l b + i.val :=
          (start_monotone l (le_of_not_gt hb)).trans (Nat.le_add_right _ _)
        exact sub_nonpos.mpr (by exact_mod_cast h)
      simp only [hb, ite_false]
      rw [actualMarkedArityRamp, max_eq_left hI]
      norm_num
  change (Real.sqrt (m : ℝ))⁻¹ * (∑ v, f v) = _
  congr 1
  calc
    _ = ∑ p : (Σ b : Fin r, Fin (l b)), f (finSigmaFinEquiv p) :=
      ((finSigmaFinEquiv (n := l)).sum_comp f).symm
    _ = ∑ b, ∑ i : Fin (l b), f (finSigmaFinEquiv ⟨b, i⟩) :=
      Fintype.sum_sigma (fun p => f (finSigmaFinEquiv p))
    _ = ∑ b, if b < j then ∑ i : Fin (l b),
        (((actualMarkedWordMultiblockPartition l x b i).1 : ℝ) - 1) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b < j
      · simp only [hb, ite_true]
        apply Finset.sum_congr rfl
        intro i _
        unfold f
        simp only [hramp, hb, ite_true, one_mul, actualMarkedWordMultiblockPartition_apply]
      · simp only [f, hramp, hb, ite_false, zero_mul, Finset.sum_const_zero]
    _ = _ := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext b
        simp
      · intro b _
        rfl

private theorem arityEndpoint_scale {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ × ℕ) :
    Real.sqrt (n : ℝ) * actualMarkedBridgeEuclideanEndpoint x 0 =
      ∑ i, (((x i).1 : ℝ) - 1) := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  change Real.sqrt (n : ℝ) *
      ((Real.sqrt (n : ℝ))⁻¹ * ((actualMarkedWordSum x).1 : ℝ)) = _
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  simp only [actualMarkedWordSum, Prod.fst_sum, Int.cast_sum, actualBCMarkedOffspringStep,
    Int.cast_sub, Int.cast_natCast, Int.cast_one]

/-- The actual path values at prefix block times are the partial sums of the corresponding
original block endpoint vector with the physical whole-path height rescaling. -/
theorem actualMarkedWordArityPath_at_prefix_block {r k : ℕ} (l : Fin r → ℕ)
    (hl : ∀ b, 0 < l b) (hM : 0 < ∑ b, l b)
    (x : Fin ((∑ b, l b) + k) → ℕ × ℕ) (j : Fin r) :
    actualMarkedWordArityPath x
        (actualMarkedBridgeBlockTime l ((∑ b, l b) + k) (Nat.le_add_right _ _) j) =
      ∑ b ∈ Finset.Iio j,
        (Real.sqrt (l b : ℝ) / Real.sqrt (((∑ b, l b) + k : ℕ) : ℝ)) *
          actualMarkedWordMultiblockEndpoints l
            (actualMarkedWordPartition (∑ b, l b) k x).1 b 0 := by
  let m := ∑ b, l b
  let n := m + k
  let u := actualMarkedBridgeBlockTime l m le_rfl j
  let t := actualMarkedBridgeBlockTime l n (Nat.le_add_right _ _) j
  let y := (actualMarkedWordPartition m k x).1
  have hN : 0 < n := hM.trans_le (Nat.le_add_right _ _)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hM
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hN
  have hu : (m : ℝ) * (u : ℝ) = (n : ℝ) * (t : ℝ) := by
    change (m : ℝ) * ((actualMarkedBridgeBlockStart l j : ℝ) / (m : ℝ)) =
      (n : ℝ) * ((actualMarkedBridgeBlockStart l j : ℝ) / (n : ℝ))
    field_simp [hmR.ne', hnR.ne']
  change actualMarkedWordArityPath x t = _
  rw [actualMarkedWordArityPath_firstBlock m k hM x t u hu,
    actualMarkedWordArityPath_at_blockStart l y hM j]
  have hRat : Real.sqrt (m : ℝ) / Real.sqrt (n : ℝ) * (Real.sqrt (m : ℝ))⁻¹ =
      (Real.sqrt (n : ℝ))⁻¹ := by
    field_simp [(Real.sqrt_pos.2 hmR).ne', (Real.sqrt_pos.2 hnR).ne']
  rw [← mul_assoc, hRat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← arityEndpoint_scale (hl b)]
  change (Real.sqrt (n : ℝ))⁻¹ *
    (Real.sqrt (l b : ℝ) * actualMarkedBridgeEuclideanEndpoint
      (actualMarkedWordMultiblockPartition l y b) 0) =
        Real.sqrt (l b : ℝ) / Real.sqrt (n : ℝ) *
          actualMarkedBridgeEuclideanEndpoint (actualMarkedWordMultiblockPartition l y b) 0
  ring

end WP.V5.Brownian.BC.OrdinaryOffspring
