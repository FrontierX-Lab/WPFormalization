import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextScaled

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem scaledChild_pos (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) {m : ℕ}
    (hm : m + 2 ≤ 3 * g - 2) : 0 < scaledChild P g [] m := by
  let p := dimension g 1 - m
  have hp : 2 ≤ p := by unfold p dimension; omega
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hr : 0 < normInt P (g - 1) [0, (p : ℤ) - 2] 0 := by
    have hs : ∀ i ∈ ([0, (p : ℤ) - 2] : List ℤ), 0 ≤ i := by
      intro i hi
      simp at hi
      omega
    rw [normInt, ite_eq_left hs]
    apply normalized_pos_valid_nonempty P _ _ (by simp) _ _ _ hc
    · simp [Stable]; omega
    · simp [p, dimension]; omega
  unfold scaledChild
  apply div_pos _ (by positivity)
  change 0 < normalizedChildren P g p [] 0
  rw [normalizedChildren_as_normInt]
  simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, zero_add,
    show g ≠ 0 by omega, ite_false]
  apply add_pos_of_pos_of_nonneg
  · apply mul_pos (by norm_num)
    refine Finset.sum_pos' (fun u _ => normInt_nonneg_profile P _ _ (by simp) _ hc) ?_
    exact ⟨0, Finset.mem_range.mpr (by omega), by simpa using hr⟩
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (normInt_nonneg_profile P _ _ (by simp) 0 hc)
        (normInt_nonneg_profile P _ _ (by simp) 0 hc))

theorem adjacent_transfer {X Y : ℕ → ℝ} (m : ℕ)
    (hy : ∀ j ≤ m + 1, 0 < Y j)
    (h : ∀ j ≤ m, X (j + 1) * Y j ≤ X j * Y (j + 1)) :
    forwardRow X (m + 1) * forwardRow Y m ≤ forwardRow X m * forwardRow Y (m + 1) := by
  apply forward_preserves_order
  intro i hi j hj hij
  apply (div_le_div_iff₀ (hy j hj) (hy i hi)).mp
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    apply le_trans _ (ih (by omega))
    exact (div_le_div_iff₀ (hy _ hj) (hy j (by omega))).mpr (h _ (by omega))

theorem scaled_minor (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (k j : ℕ) (hk : 2 ≤ k) (he : k + (j + 1) = 3 * g - 2)
    (h : let W := scaledChild P g []
         let N := orderNumerator (3 * g - 2) W
         ∀ i ≤ j, N (i + 1) * W i ≤ N i * W (i + 1)) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) ≤ mixedJ P g k ^ 2 := by
  have ht := adjacent_transfer j
    (X := orderNumerator (3 * g - 2) (scaledChild P g [])) (Y := scaledChild P g [])
    (fun i hi => scaledChild_pos P hg (by omega)) h
  simp only [orderNumerator, forward_inverse] at ht
  rw [mixedJ_rational_row P hg (k - 1) (j + 2) (by omega),
    mixedJ_rational_row P hg (k + 1) j (by omega),
    mixedJ_rational_row P hg k (j + 1) (by omega)]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have ho : 0 < (oddFactorial l : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero _))
  rw [← he] at ht
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ, oddFactorial_succ,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, ratioWeight] at ht ⊢
  field_simp
  convert ht using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
