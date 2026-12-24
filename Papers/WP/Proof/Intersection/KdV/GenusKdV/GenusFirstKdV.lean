import Papers.WP.Proof.Intersection.KdV.GenusKdV.Basic

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem tauCorrelator_first_kdv_separating (g : ℕ) (L : List ℤ)
    (hd : L.sum=3*(g:ℤ)-2+L.length) :
    WP.descendantConvolution (fun I => tauCorrelator (0::0::I))
      (fun I => tauCorrelator (0::0::I)) L =
      ∑ j ∈ Finset.range (g+1), WP.descendantConvolution
        (fun I => tauPsi j (0::0::I)) (fun I => tauPsi (g-j) (0::0::I)) L := by
  unfold WP.descendantConvolution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  apply tauPsi_sum_product
  have hs := WP.selected_partition_sum L I
  have hl := WP.selected_partition_length L I
  simp only [List.sum_cons, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one]
  omega

/-- Actual first KdV with the exact genus of both the handle and every ordered
separating pair. This covers all signed tails on the original dimension. -/
theorem tauPsi_first_kdv_of_dimension (g : ℕ) (hg : 1≤g) (L : List ℤ)
    (hd : L.sum=3*(g:ℤ)-2+L.length) :
    tauPsi g (1::0::L) = tauPsi (g-1) (List.replicate 4 0++L)/12+
      (1/2:ℝ)*∑ j ∈ Finset.range (g+1), WP.descendantConvolution
        (fun I => tauPsi j (0::0::I)) (fun I => tauPsi (g-j) (0::0::I)) L := by
  rw [tauPsi_eq_of_dimension g _ (by
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega)]
  rw [tauPsi_eq_of_dimension (g-1) _ (by
    simp only [List.sum_append, List.sum_replicate, nsmul_zero, zero_add,
      List.length_append, List.length_replicate, Nat.cast_add, Nat.cast_ofNat]
    omega)]
  rw [tauCorrelator_first_kdv, tauCorrelator_first_kdv_separating g L hd]

end WP.Analysis.DifferentialPolynomials
