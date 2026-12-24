import Papers.WP.Proof.Intersection.KdV.GenusKdV.NumericalTheory
import Papers.WP.Proof.Intersection.KdV.GenusKdV.GenusFirstKdV
/-! The constructed numerical tau potential has the actual genus-zero first
KdV equation. The genus-minus-one coefficient vanishes by proved support. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsAllGenusKdVProof
open WP.Analysis.DifferentialPolynomials

lemma tau_zero_first_kdv (L : List ℤ) :
    tauPsi 0 (1::0::L) = (1/2:ℝ)*descendantConvolution
      (fun I => tauPsi 0 (0::0::I)) (fun I => tauPsi 0 (0::0::I)) L := by
  by_cases hd : L.sum = -2+L.length
  · rw [tauPsi_eq_of_dimension 0 _ (by
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega)]
    have hz : tauCorrelator (List.replicate 4 0++L) = 0 := by
      apply eq_zero_of_negative_genus_dimension tauCorrelator tauCorrelator_support
      simp only [List.sum_append,List.sum_replicate,nsmul_zero,zero_add,
        List.length_append,List.length_replicate,Nat.cast_add,Nat.cast_ofNat]
      omega
    rw [tauCorrelator_first_kdv,hz,tauCorrelator_first_kdv_separating 0 L (by simpa using hd)]
    norm_num [Finset.sum_range_succ]
  · rw [tauPsi_vanish 0 _ (Or.inr (Or.inr (by
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega)))]
    have hz : descendantConvolution
        (fun I => tauPsi 0 (0::0::I)) (fun I => tauPsi 0 (0::0::I)) L = 0 := by
      unfold descendantConvolution
      apply Finset.sum_eq_zero
      intro I _hI
      dsimp only
      have hsum := selected_partition_sum L I
      have hlen := selected_partition_length L I
      by_cases ha : (0::0::selected L I).sum = -3+(0::0::selected L I).length
      · have hb : (0::0::selected L ((Finset.range L.length)\I)).sum ≠
            3*((0:ℕ):ℤ)-3+(0::0::selected L ((Finset.range L.length)\I)).length := by
          simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one] at ha ⊢
          omega
        rw [tauPsi_vanish 0 _ (Or.inr (Or.inr hb)),mul_zero]
      · have ha' : (0::0::selected L I).sum ≠ 3*((0:ℕ):ℤ)-3+(0::0::selected L I).length := by
          simpa only [Nat.cast_zero,mul_zero,zero_sub] using ha
        rw [tauPsi_vanish 0 _ (Or.inr (Or.inr ha')),zero_mul]
    rw [hz,mul_zero]

lemma genus_zero_first_kdv_descendants (P : PsiTheory) (L : List ℤ) :
    P.psi 0 (1::0::L) = (1/2:ℝ)*∑ I ∈ (Finset.range L.length).powerset,
      P.psi 0 (List.replicate 2 0++selected L I)*
        P.psi 0 (List.replicate 2 0++selected L ((Finset.range L.length)\I)) := by
  simp_rw [psi_eq_tauPsi]
  exact tau_zero_first_kdv L

end WP.V5.FoundationsAllGenusKdVProof
