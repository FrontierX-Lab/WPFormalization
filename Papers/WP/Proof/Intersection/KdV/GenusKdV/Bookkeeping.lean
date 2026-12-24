import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.FirstKdVCoefficients
import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.ZeroDescendants

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- A nonnegative, stable genus satisfying the original signed dimension equation. -/
def hasStableGenus (L : List ℤ) : Prop :=
  ∃ g : ℕ, WP.Stable g L.length ∧ L.sum=3*(g:ℤ)-3+L.length

theorem hasStableGenus_perm {L M : List ℤ} (hp : L.Perm M) :
    hasStableGenus L ↔ hasStableGenus M := by
  simp only [hasStableGenus, hp.length_eq, hp.sum_eq]

@[simp] theorem not_hasStableGenus_nil : ¬hasStableGenus [] := by
  rintro ⟨g, hs, hd⟩
  simp only [WP.Stable, List.length_nil, List.sum_nil, Nat.cast_zero] at hs hd
  omega

theorem hasStableGenus_base_zero : hasStableGenus [0,0,0] := by
  exact ⟨0, by norm_num [WP.Stable], by norm_num⟩

theorem hasStableGenus_base_one : hasStableGenus [1] := by
  exact ⟨1, by norm_num [WP.Stable], by norm_num⟩

theorem merger_sum (p : ℤ) (L : List ℤ) (j : ℕ) (hj : j < L.length) :
    (((p+L[j]!-1)::L.eraseIdx j).sum) = (p::L).sum-1 := by
  have hs : L[j]!+(L.eraseIdx j).sum=L.sum := by simp [hj]
  simp only [List.sum_cons]
  omega

theorem hasStableGenus_of_merger (p : ℤ) (L : List ℤ) (j : ℕ) (hj : j < L.length)
    (h : hasStableGenus ((p+L[j]!-1)::L.eraseIdx j)) : hasStableGenus (p::L) := by
  obtain ⟨g, hs, hd⟩ := h
  have hlen : (L.eraseIdx j).length+1=L.length := by
    rw [List.length_eraseIdx_of_lt hj]
    omega
  refine ⟨g, ?_, ?_⟩
  · simp only [WP.Stable, List.length_cons] at hs ⊢
    omega
  · rw [merger_sum p L j hj] at hd
    simp only [List.length_cons] at hd ⊢
    omega

theorem hasStableGenus_of_handle (a b : ℤ) (L : List ℤ)
    (h : hasStableGenus (a::b::L)) : hasStableGenus ((a+b+2)::L) := by
  obtain ⟨g, hs, hd⟩ := h
  refine ⟨g+1, ?_, ?_⟩
  · simp only [WP.Stable, List.length_cons] at hs ⊢
    omega
  · simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hd ⊢
    omega

theorem hasStableGenus_of_separating (a b : ℤ) (L : List ℤ) (I : Finset ℕ)
    (hA : hasStableGenus (a::WP.selected L I))
    (hB : hasStableGenus (b::WP.selected L ((Finset.range L.length)\I))) :
    hasStableGenus ((a+b+2)::L) := by
  obtain ⟨gA, hsA, hdA⟩ := hA
  obtain ⟨gB, hsB, hdB⟩ := hB
  have hlen := WP.selected_partition_length L I
  have hsum := WP.selected_partition_sum L I
  refine ⟨gA+gB, ?_, ?_⟩
  · simp only [WP.Stable, List.length_cons] at hsA hsB ⊢
    omega
  · simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hdA hdB ⊢
    omega

theorem nonnegative_eraseIdx (L : List ℤ) (hL : ∀ k ∈ L, 0 ≤ k) (j : ℕ) (hj : j < L.length) :
    ∀ k ∈ L.eraseIdx j, 0 ≤ k := by
  intro k hk
  exact hL k ((List.getElem_cons_eraseIdx_perm hj).mem_iff.mp (by simp [hk]))

theorem nonnegative_selected (L : List ℤ) (hL : ∀ k ∈ L, 0 ≤ k) (I : Finset ℕ) :
    ∀ k ∈ WP.selected L I, 0 ≤ k := by
  intro k hk
  exact hL k ((WP.selected_partition_perm L I).mem_iff.mp (List.mem_append_left _ hk))

theorem sum_toNat_lt_of_sum_lt (A B : List ℤ) (hA : ∀ k ∈ A, 0 ≤ k)
    (hAB : A.sum < B.sum) : A.sum.toNat < B.sum.toNat := by
  have hnonneg := List.sum_nonneg hA
  omega

theorem separating_sum_lt (a b : ℤ) (L : List ℤ) (I : Finset ℕ)
    (hA : 0 ≤ a) (hB : 0 ≤ b) (hL : ∀ k ∈ L, 0 ≤ k) :
    (a::WP.selected L I).sum < ((a+b+2)::L).sum ∧
      (b::WP.selected L ((Finset.range L.length)\I)).sum < ((a+b+2)::L).sum := by
  have hs := WP.selected_partition_sum L I
  have hnA := List.sum_nonneg (nonnegative_selected L hL I)
  have hnB := List.sum_nonneg (nonnegative_selected L hL ((Finset.range L.length)\I))
  simp only [List.sum_cons]
  omega

end WP.Analysis.DifferentialPolynomials
