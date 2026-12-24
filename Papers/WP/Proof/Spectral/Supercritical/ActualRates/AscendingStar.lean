import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.SourceRates

/-! The weighted-star spectra in the increasing order used in (17.8). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SupercriticalStar

/-- Equation (17.8) with the positive star eigenvalues and physical
diagonal rates both listed in increasing order. -/
theorem weighted_star_increasing_rates {n : ℕ} (m₀ : ℝ) (m κ : Fin n → ℝ)
    (hm₀ : 0 < m₀) (hm : ∀ i, 0 < m i) (hκ : ∀ i, 0 < κ i) :
    let d := fun j : Fin (Fintype.card (Fin n)) =>
      (rateMatrix_hermitian m κ).eigenvalues₀ j.rev
    let μ := fun j : Fin (Fintype.card (Fin n)) =>
      (starMatrix_hermitian m₀ m κ).eigenvalues₀ j.rev
    Monotone d ∧ Monotone μ ∧ ∀ j, d j ≤ μ j ∧ μ j ≤ d j / (1 - leafFraction m₀ m) := by
  dsimp only
  refine ⟨?_, ?_, fun j => weighted_star_ordered_rates m₀ m κ hm₀ hm hκ j.rev⟩
  · intro i j hij
    exact (rateMatrix_hermitian m κ).eigenvalues₀_antitone (by simpa using hij)
  · intro i j hij
    exact (starMatrix_hermitian m₀ m κ).eigenvalues₀_antitone (by simpa using hij)


private theorem monotone_fin_closed_prefix_iff {n : ℕ} (f : Fin n → ℝ)
    (hf : Monotone f) (j : Fin n) (Λ : ℝ) :
    j.val < ((Finset.univ : Finset (Fin n)).filter fun i => f i ≤ Λ).card ↔ f j ≤ Λ := by
  classical
  constructor
  · intro h
    by_contra! hj
    have hsub : (Finset.univ.filter fun i => f i ≤ Λ) ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge fun hij => (not_le_of_gt hj)
        ((hf hij).trans (Finset.mem_filter.mp hi).2)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact (not_lt_of_ge hcard) h
  · intro h
    have hsub : Finset.Iic j ⊆ (Finset.univ.filter fun i => f i ≤ Λ) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf (Finset.mem_Iic.mp hi)).trans h⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega

/-- The closed positive prefix has more than j points exactly when the
j-th increasing positive star eigenvalue is in the window. Repeated
eigenvalues contribute their whole multiplicity at the endpoint. -/
theorem weighted_star_increasing_eigenvalue_prefix_iff {n : ℕ} (m₀ : ℝ)
    (m κ : Fin n → ℝ) (hm₀ : 0 < m₀) (hm : ∀ i, 0 < m i) (hκ : ∀ i, 0 < κ i)
    (j : Fin (Fintype.card (Fin n))) (Λ : ℝ) :
    j.val < starPositiveCount m₀ m κ Λ ↔
      (starMatrix_hermitian m₀ m κ).eigenvalues₀ j.rev ≤ Λ := by
  classical
  let h := starMatrix_hermitian m₀ m κ
  let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fin.revPerm.trans e₀
  have he (i : Fin (Fintype.card (Fin n))) : h.eigenvalues (e i) = h.eigenvalues₀ i.rev := by
    unfold Matrix.IsHermitian.eigenvalues
    change h.eigenvalues₀ (e₀.symm (e₀ i.rev)) = _
    rw [e₀.symm_apply_apply]
  have hpos (i : Fin n) : 0 < h.eigenvalues i :=
    (starMatrix_posDef m₀ m κ hm₀ hm hκ).eigenvalues_pos i
  have hrank := (weighted_star_increasing_rates m₀ m κ hm₀ hm hκ).2.1
  have hcard : starPositiveCount m₀ m κ Λ =
      ((Finset.univ : Finset (Fin (Fintype.card (Fin n)))).filter
        fun i => h.eigenvalues₀ i.rev ≤ Λ).card := by
    unfold starPositiveCount
    rw [Finset.card_filter,Finset.card_filter]
    change (∑ i : Fin n, if 0 < h.eigenvalues i ∧ h.eigenvalues i ≤ Λ then (1:ℕ) else 0) = _
    have hEq := e.sum_comp (fun i => if h.eigenvalues i ≤ Λ then (1:ℕ) else 0)
    simpa only [hpos,true_and,he] using hEq.symm
  rw [hcard]
  exact monotone_fin_closed_prefix_iff (fun i => h.eigenvalues₀ i.rev) hrank j Λ

end WP.V5.Spectral.SupercriticalStar
