import Papers.WP.Proof.HigherOrder.V5AllPrincipalUncorrectedPoles
import Papers.WP.Proof.HigherOrder.V5QuotientPoleRecursion
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Repr2 Set Filter Asymptotics
open scoped Topology

lemma origin_inverse_weight_mul (m n:ℕ) (x:ℝ) :
    originInverseWeight m x*originInverseWeight n x=originInverseWeight (m+n) x := by
  simp only [originInverseWeight,pow_add,mul_inv]

lemma all_quotient_origin_weight (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) :
    ∀ j:ℕ, 1 ≤ j →
      (fun x:ℝ=>uncorrectedPoissonQuotient p j x)
        =O[𝓝[>] (0:ℝ)] originInverseWeight (2*j-2) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have hsum : (fun x:ℝ=>∑ i∈Finset.range k,uncorrectedPoissonQuotient p (i+1) x*
        PowerSeries.coeff (k+1-(i+1)) poissonStirlingSeries/(Psi x)^(k+1-(i+1)))
        =O[𝓝[>] (0:ℝ)] originInverseWeight (2*(k+1)-2) := by
      have hs : (∑ i∈Finset.range k,(fun x:ℝ=>uncorrectedPoissonQuotient p (i+1) x*
          PowerSeries.coeff (k+1-(i+1)) poissonStirlingSeries/(Psi x)^(k+1-(i+1))))
          =O[𝓝[>] (0:ℝ)] originInverseWeight (2*(k+1)-2) := by
        apply IsBigO.sum
        intro i hi
        have hik: i<k := Finset.mem_range.mp hi
        have hR := ih (i+1) (by omega) (by omega)
        have hD := (origin_inverse_psi_power_bound (k+1-(i+1))
          (2*(k+1-(i+1))) le_rfl).const_mul_left
            (PowerSeries.coeff (k+1-(i+1)) poissonStirlingSeries)
        have hb := hR.mul hD
        apply hb.congr
        · intro x
          simp only [div_eq_mul_inv]
          ring
        · intro x
          rw [origin_inverse_weight_mul]
          congr 1
          omega
      convert hs using 1
      ext x
      simp only [Finset.sum_apply]
    have hb := (all_uncorrected_principal_poles_weight P p hp (k+1) (by omega)).sub hsum
    apply hb.congr_left
    intro x
    exact (uncorrected_quotient_successor p k x).symm

lemma all_quotient_origin_rate (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) :
    ∀ j:ℕ, 1 ≤ j → (fun x:ℝ=>uncorrectedPoissonQuotient p j x)
      =O[𝓝[>] (0:ℝ)] (fun x=>Real.rpow (Psi x) (1-(j:ℝ))) := by
  intro j hj
  exact (all_quotient_origin_weight P p hp j hj).congr' EventuallyEq.rfl (source_principal_pole_rate j hj)
end WP.HigherOrder.V5
