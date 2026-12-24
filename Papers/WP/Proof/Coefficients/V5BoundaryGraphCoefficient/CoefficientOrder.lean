import Mathlib

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

lemma coeff_mul_nonnegative (A B : PowerSeries ℝ)
    (hA : ∀ n, 0 ≤ PowerSeries.coeff n A) (hB : ∀ n, 0 ≤ PowerSeries.coeff n B) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (A*B) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg (fun q _ => mul_nonneg (hA q.1) (hB q.2))

lemma coeff_mul_mono (A B C D : PowerSeries ℝ)
    (hB : ∀ n, 0 ≤ PowerSeries.coeff n B) (hC : ∀ n, 0 ≤ PowerSeries.coeff n C)
    (hAC : ∀ n, PowerSeries.coeff n A ≤ PowerSeries.coeff n C)
    (hBD : ∀ n, PowerSeries.coeff n B ≤ PowerSeries.coeff n D) (n : ℕ) :
    PowerSeries.coeff n (A*B) ≤ PowerSeries.coeff n (C*D) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  exact Finset.sum_le_sum (fun q _ => mul_le_mul (hAC q.1) (hBD q.2) (hB q.2) (hC q.1))

lemma coeff_mul_majorant (A B C D : PowerSeries ℝ) (E F : ℝ)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hB : ∀ n, 0 ≤ PowerSeries.coeff n B) (hC : ∀ n, 0 ≤ PowerSeries.coeff n C)
    (hAC : ∀ n, PowerSeries.coeff n A ≤ E*PowerSeries.coeff n C)
    (hBD : ∀ n, PowerSeries.coeff n B ≤ F*PowerSeries.coeff n D) (n : ℕ) :
    PowerSeries.coeff n (A*B) ≤ E*F*PowerSeries.coeff n (C*D) := by
  have _ := hF
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  calc
    _ ≤ (E*PowerSeries.coeff q.1 C)*(F*PowerSeries.coeff q.2 D) :=
      mul_le_mul (hAC q.1) (hBD q.2) (hB q.2) (mul_nonneg hE (hC q.1))
    _ = _ := by ring

lemma coeff_prod_nonnegative {ι : Type*} (s : Finset ι) (A : ι → PowerSeries ℝ)
    (hA : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (A i)) :
    ∀ n, 0 ≤ PowerSeries.coeff n (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp only [Finset.prod_empty,PowerSeries.coeff_one]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact coeff_mul_nonnegative _ _ (hA i (Finset.mem_insert_self _ _))
      (ih (fun k hk => hA k (Finset.mem_insert_of_mem hk)))

lemma coeff_prod_mono {ι : Type*} (s : Finset ι) (A B : ι → PowerSeries ℝ)
    (hA : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (A i))
    (hB : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (B i))
    (hAB : ∀ i ∈ s, ∀ n, PowerSeries.coeff n (A i) ≤ PowerSeries.coeff n (B i)) :
    ∀ n, PowerSeries.coeff n (∏ i ∈ s, A i) ≤ PowerSeries.coeff n (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact coeff_mul_mono _ _ _ _
      (coeff_prod_nonnegative s A (fun k hk => hA k (Finset.mem_insert_of_mem hk)))
      (hB i (Finset.mem_insert_self _ _)) (hAB i (Finset.mem_insert_self _ _))
      (ih (fun k hk => hA k (Finset.mem_insert_of_mem hk))
        (fun k hk => hB k (Finset.mem_insert_of_mem hk))
        (fun k hk => hAB k (Finset.mem_insert_of_mem hk)))

lemma coeff_prod_majorant {ι : Type*} (s : Finset ι) (A B : ι → PowerSeries ℝ) (E : ι → ℝ)
    (hE : ∀ i ∈ s, 0 ≤ E i)
    (hA : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (A i))
    (hB : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (B i))
    (hAB : ∀ i ∈ s, ∀ n, PowerSeries.coeff n (A i) ≤ E i*PowerSeries.coeff n (B i)) :
    ∀ n, PowerSeries.coeff n (∏ i ∈ s, A i) ≤
      (∏ i ∈ s, E i)*PowerSeries.coeff n (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact coeff_mul_majorant _ _ _ _ _ _ (hE i (Finset.mem_insert_self _ _))
      (Finset.prod_nonneg (fun k hk => hE k (Finset.mem_insert_of_mem hk)))
      (coeff_prod_nonnegative s A (fun k hk => hA k (Finset.mem_insert_of_mem hk)))
      (hB i (Finset.mem_insert_self _ _)) (hAB i (Finset.mem_insert_self _ _))
      (ih (fun k hk => hE k (Finset.mem_insert_of_mem hk))
        (fun k hk => hA k (Finset.mem_insert_of_mem hk))
        (fun k hk => hB k (Finset.mem_insert_of_mem hk))
        (fun k hk => hAB k (Finset.mem_insert_of_mem hk)))

end WP.V5.Stage1.BoundaryGraph
