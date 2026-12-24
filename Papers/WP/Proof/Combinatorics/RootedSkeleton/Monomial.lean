import Papers.WP.Proof.Combinatorics.SkeletonSeries.NormalizedSum
import Mathlib.RingTheory.PowerSeries.Trunc

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedSkeleton
variable {q : ℕ}

/-- Fix the inherited cusp degree only at the selected original vertices.
The series are actual input series, not a target-bound interface. -/
def fixedRootSeries (U : Finset (Fin q)) (d : Fin q → ℕ) (f : Fin q → PowerSeries ℝ) (i : Fin q) :
    PowerSeries ℝ := if i∈U then PowerSeries.monomial (d i) (PowerSeries.coeff (d i) (f i)) else f i

lemma fixedRootSeries_coeff (U : Finset (Fin q)) (d j : Fin q → ℕ)
    (f : Fin q → PowerSeries ℝ) (i : Fin q) :
    PowerSeries.coeff (j i) (fixedRootSeries U d f i)=
      if (i∈U → j i=d i) then PowerSeries.coeff (j i) (f i) else 0 := by
  by_cases hi : i∈U
  · by_cases hj : j i=d i <;> simp [fixedRootSeries,hi,PowerSeries.coeff_monomial,hj]
  · simp [fixedRootSeries,hi]

lemma fixedRootSeries_product (U : Finset (Fin q)) (d : Fin q → ℕ)
    (f : Fin q → PowerSeries ℝ) :
    (∏ i, fixedRootSeries U d f i)=
      PowerSeries.monomial (∑ i∈U, d i) (∏ i∈U, PowerSeries.coeff (d i) (f i))*
        ∏ i∈Finset.univ\U, f i := by
  have hU : (∏ i∈U, fixedRootSeries U d f i)=
      ∏ i∈U, PowerSeries.monomial (d i) (PowerSeries.coeff (d i) (f i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact ite_eq_left hi
  have hO : (∏ i∈Finset.univ\U, fixedRootSeries U d f i)=∏ i∈Finset.univ\U, f i := by
    apply Finset.prod_congr rfl
    intro i hi
    exact ite_eq_right (Finset.mem_sdiff.mp hi).2
  calc
    _ = (∏ i∈U, fixedRootSeries U d f i)*(∏ i∈Finset.univ\U, fixedRootSeries U d f i) :=
      ((mul_comm _ _).trans (Finset.prod_sdiff (Finset.subset_univ U))).symm
    _ = _ := by rw [hU,hO,PowerSeries.prod_monomial]

/-- Exact fixed-inherited-degree extraction, including the impossible n<a0
branch. There is no truncated coefficient convention hiding that branch. -/
theorem fixedRootSeries_product_coeff (U : Finset (Fin q)) (d : Fin q → ℕ)
    (f : Fin q → PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (∏ i, fixedRootSeries U d f i)=
      if (∑ i∈U, d i)≤n then
        (∏ i∈U, PowerSeries.coeff (d i) (f i))*
          PowerSeries.coeff (n-(∑ i∈U, d i)) (∏ i∈Finset.univ\U, f i)
      else 0 := by
  rw [fixedRootSeries_product,PowerSeries.monomial_eq_C_mul_X_pow,mul_assoc,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

lemma product_fixed_coeff (U : Finset (Fin q)) (d j : Fin q → ℕ)
    (f : Fin q → PowerSeries ℝ) :
    (∏ i, ((j i).factorial : ℝ)*PowerSeries.coeff (j i) (fixedRootSeries U d f i))=
      if (∀ i∈U, j i=d i) then ∏ i, ((j i).factorial : ℝ)*PowerSeries.coeff (j i) (f i) else 0 := by
  by_cases h : ∀ i∈U, j i=d i
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    rw [fixedRootSeries_coeff,ite_eq_left (h i)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [fixedRootSeries_coeff,ite_eq_right (fun h => hj (h hi)),mul_zero]

end WP.V5.Stage1.RootedSkeleton
