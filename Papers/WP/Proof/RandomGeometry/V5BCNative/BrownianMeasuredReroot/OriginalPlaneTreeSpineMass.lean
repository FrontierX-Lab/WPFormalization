import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltLevels

/-! Uniqueness of a bounded critical generating function, with a uniform
finite truncation error. The total is over the actual finite forests. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

private theorem prod_err {u v a b δ : ℝ}
    (hu : u ≤ 2) (hv : v ≤ 2) (hau : a ≤ u) (hbv : b ≤ v)
    (ha : u - a ≤ δ) (hb : v - b ≤ δ) (hd : δ ≤ 2) :
    u * v - a * b ≤ 4 - (2 - δ) ^ 2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hbv)
  have h₂ := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hau)
  have h₄ := mul_le_mul (sub_le_sub_left ha 2) (sub_le_sub_left hb 2)
    (sub_nonneg.mpr hd) (by linarith : 0 ≤ 2 - (u - a))
  linarith only [h₁, h₂, h₄]

private theorem critical_error (w f : ℤ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (hrec : ∀ x, w x + (∑ m : Fin 3, f (offspring x m)) * f x / 12 = f x)
    (n : ℕ) (x : ℤ) : 0 ≤ total w n x ∧ total w n x ≤ f x ∧
      f x - total w n x ≤ 4 / ((n : ℝ) + 2) := by
  induction n generalizing x with
  | zero =>
    have := hf x
    simp only [total, trees, Finset.sum_empty, Nat.cast_zero, zero_add, sub_zero]
    exact ⟨le_rfl, this.1, by linarith⟩
  | succ n ih =>
    rw [total_recursion, Nat.cast_succ]
    have ht := Finset.sum_nonneg (s := Finset.univ) fun m => fun _ => (ih (offspring x m)).1
    refine ⟨add_nonneg (hw _) (div_nonneg (mul_nonneg ht (ih x).1) (by norm_num)), ?_, ?_⟩
    · conv_rhs => rw [← hrec x]
      have hsum := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => (ih (offspring x i)).2.1)
      exact add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul hsum (ih x).2.1 (ih x).1 (ht.trans hsum)) (by norm_num)) _
    · have hd : 4 / ((n : ℝ) + 2) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h (m : Fin 3) := prod_err (hf (offspring x m)).2 (hf x).2
        (ih _).2.1 (ih x).2.1 (ih _).2.2 (ih x).2.2 hd
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      push_cast at hsum
      have he : 3 * (4 - (2 - 4 / ((n : ℝ) + 2)) ^ 2) ≤ 12 * (4 / (n + 1 + 2 : ℝ)) := by
        field_simp
        linarith
      linarith only [hsum, he, hrec x]

theorem critical_sum (w f : ℤ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (hrec : ∀ x, w x + (∑ m : Fin 3, f (offspring x m)) * f x / 12 = f x)
    (x : ℤ) : HasSum (fun t => mass w t x) (f x) := by
  have h₀ (t : Forest) (y : ℤ) : 0 ≤ mass w t y := by
    induction t generalizing y with
    | nil => exact hw _
    | node i l r hl hr => exact div_nonneg (mul_nonneg (hl _) (hr _)) (by norm_num)
  change Tendsto (fun F : Finset Forest => ∑ t ∈ F, mass w t x) atTop (𝓝 (f x))
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε)
  have hlt : 4 / ((n : ℝ) + 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hn]
  refine ⟨trees n, fun F hF => ?_⟩
  let N := F.sup BinaryTree.numNodes + 1
  have hsub : F ⊆ trees N := fun _ ht =>
    mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  have h₁ : (∑ t ∈ F, mass w t x) ≤ f x :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => h₀ _ _)).trans
      (critical_error w f hw hf hrec N x).2.1
  have h₂ : total w n x ≤ ∑ t ∈ F, mass w t x :=
    Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => h₀ _ _)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith only [h₂, hlt, (critical_error w f hw hf hrec n x).2.2]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
