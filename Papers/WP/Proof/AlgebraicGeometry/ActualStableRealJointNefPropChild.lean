import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropProjection

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

theorem F_cut {g l k : ℕ} (hl : l ≤ 3 * g) (f : ℕ → ℝ)
    (h : ∀ j, l < j → f (k + j) = 0) :
    F g f k = ∑ j ∈ Finset.range (l + 1), realCoeff (barK 0) j * f (k + j) := by
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl))
  intro j _ hj
  rw [h j (by simp only [Finset.mem_range] at hj; omega),mul_zero]

theorem F_child (P : PsiTheory) {g k : ℕ} (hg : 2 ≤ g) (d : List ℕ) (hl : d.length ≤ 1)
    (hd : (k :: d).sum ≤ dimension g (d.length + 1)) :
    F g (fun i => normalized P g (i :: d) 0) k =
      normalizedChildren P g k (d.map Int.ofNat) 0 := by
  have h := normalized_kernel_operator P g k d 0
    (by unfold complexity; omega) hd ⟨le_rfl,y₀_pos.le⟩ 0 (Nat.zero_le _)
  simp only [Nat.sub_zero,zero_add,add_zero] at h
  rw [F_cut (l := deficit g (k :: d)) (by simp [deficit,dimension]; omega)]
  · exact h
  intro j hj
  apply normalized_excess
  simp [deficit,dimension] at hj ⊢
  omega

theorem W_eq (P : PsiTheory) {g k : ℕ} (hg : 2 ≤ g) (hk : k ≤ 3 * g - 2) :
    W P g k = normalizedChildren P g k [] 0 :=
  F_child P hg [] (by simp) (by simp [dimension]; omega)

theorem projected (P : PsiTheory) {g i v : ℕ} (hg : 2 ≤ g) (hi : i + v ≤ 3 * g - 1) :
    F g (fun b => normalized P g [i,b] 0) v =
      normalizedChildren P g v [i] 0 := by
  have he : (fun b => normalized P g [i,b] 0) = fun b => normalized P g [b,i] 0 :=
    funext fun b => normalized_perm P g (List.Perm.swap b i []) 0
  rw [he]
  exact F_child P hg [i] (by simp) (by simp [dimension]; omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
