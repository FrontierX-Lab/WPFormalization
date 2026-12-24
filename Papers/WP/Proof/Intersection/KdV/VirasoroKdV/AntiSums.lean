import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.WeightedDerivatives

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- Ordered sum over pairs of nonnegative indices with sum `n-1`; empty at zero. -/
def antiSum {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A) : A :=
  ∑ i : Fin n, f i (n-1-i)

@[simp] theorem antiSum_zero {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) :
    antiSum 0 f = 0 := by simp [antiSum]

theorem antiSum_swap {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A) :
    antiSum n f = antiSum n (fun i j => f j i) := by
  rw [antiSum, antiSum,
    Fin.sum_univ_eq_sum_range (fun i => f i (n-1-i)) n,
    Fin.sum_univ_eq_sum_range (fun i => f (n-1-i) i) n]
  rw [← Finset.sum_range_reflect (fun i => f (n-1-i) i) n]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 2
  omega

theorem antiSum_succ_right {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A) :
    antiSum (n+1) f = antiSum n (fun i j => f i (j+1)) + f n 0 := by
  simp only [antiSum, Nat.add_sub_cancel]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  omega

theorem antiSum_add {A : Type*} [AddCommMonoid A] (n : ℕ) (f g : ℕ → ℕ → A) :
    antiSum n (fun i j => f i j+g i j) = antiSum n f+antiSum n g := by
  simp only [antiSum, Finset.sum_add_distrib]

theorem antiSum_sub {A : Type*} [AddCommGroup A] (n : ℕ) (f g : ℕ → ℕ → A) :
    antiSum n (fun i j => f i j-g i j) = antiSum n f-antiSum n g := by
  simp only [antiSum, Finset.sum_sub_distrib]

theorem antiSum_mul_left {A : Type*} [CommRing A] (n : ℕ) (a : A) (f : ℕ → ℕ → A) :
    antiSum n (fun i j => a*f i j) = a*antiSum n f := by
  simp only [antiSum, Finset.mul_sum]

theorem spatialDerivative_antiSum (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    spatialDerivative (antiSum n f) = antiSum n (fun i j => spatialDerivative (f i j)) := by
  simp only [antiSum, map_sum]

theorem formalLenardOperator_antiSum (n : ℕ) (f : ℕ → ℕ → TimeSeries) :
    formalLenardOperator (antiSum n f) = antiSum n (fun i j => formalLenardOperator (f i j)) := by
  simp only [formalLenardOperator, Function.iterate_succ_apply',
    Function.iterate_zero_apply, spatialDerivative_antiSum,
    antiSum_add, antiSum_mul_left]

end WP.Analysis.DifferentialPolynomials
