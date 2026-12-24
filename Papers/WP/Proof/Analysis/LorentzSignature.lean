import Papers.WP.Proof.Analysis.HodgeIndexLinearAlgebra

/-! The genuine diagonal Lorentz form in every finite dimension.
This supplies concrete examples of the index theorem, not geometric classes. -/
noncomputable section
namespace WP.NefFoundations

open QuadraticMap

def lorentzWeight (n : ℕ) (i : Fin (n+1)) : ℝ := if i=0 then 1 else -1

def lorentzQuadratic (n : ℕ) : QuadraticForm ℝ (Fin (n+1) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (lorentzWeight n)

theorem lorentzQuadratic_positive_index (n : ℕ) : sigPos (lorentzQuadratic n)=1 := by
  rw [lorentzQuadratic,QuadraticForm.sigPos_weightedSumSquares]
  have he : {i : Fin (n+1) | 0<lorentzWeight n i}=({0}:Set (Fin (n+1))) := by
    ext i
    by_cases hi : i=0 <;> simp [lorentzWeight,hi]
  rw [he,Set.ncard_singleton]

theorem lorentzQuadratic_apply (n : ℕ) (x : Fin (n+1) → ℝ) :
    lorentzQuadratic n x = (x 0)^2-∑i : Fin n,(x i.succ)^2 := by
  rw [lorentzQuadratic,QuadraticMap.weightedSumSquares_apply,Fin.sum_univ_succ]
  simp only [lorentzWeight,ite_true,smul_eq_mul,one_mul,Fin.succ_ne_zero,ite_false,neg_mul,one_mul]
  rw [Finset.sum_neg_distrib]
  simp only [pow_two]
  ring

theorem lorentz_reverse_cauchy_schwarz (n : ℕ) (x y : Fin (n+1) → ℝ)
    (hx : 0≤lorentzQuadratic n x) :
    lorentzQuadratic n x*lorentzQuadratic n y ≤
      ((lorentzQuadratic n).associated x y)^2 := by
  have h := reverse_cauchy_schwarz_of_nonneg (lorentzQuadratic n).associated
    (LinearMap.BilinForm.isSymm_iff.mpr (QuadraticForm.associated_isSymm ℝ _)) (by
      rw [QuadraticMap.toQuadraticMap_associated,lorentzQuadratic_positive_index]) x y
    (by simpa only [QuadraticMap.associated_eq_self_apply] using hx)
  simpa only [QuadraticMap.associated_eq_self_apply] using h

end WP.NefFoundations
