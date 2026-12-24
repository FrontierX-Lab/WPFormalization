import Mathlib

noncomputable section

namespace WP.Geometry.HyperbolicThin

/-- Every matrix commuting with a nonscalar real `2 × 2` matrix is in the
literal two-dimensional span of that matrix and the identity. -/
theorem commuting_matrix_scalar_representation (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hnon : A 0 0 ≠ A 1 1 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0)
    (hcomm : A*B=B*A) : ∃ s t : ℝ, B=s • A+t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h00 : A 0 1 * B 1 0 = B 0 1 * A 1 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have h01 : (A 0 0-A 1 1)*B 0 1 = A 0 1*(B 0 0-B 1 1) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    nlinarith
  have h10 : (A 0 0-A 1 1)*B 1 0 = A 1 0*(B 0 0-B 1 1) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hcomm
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    nlinarith
  by_cases hb : A 0 1=0
  · by_cases hc : A 1 0=0
    · have ha : A 0 0-A 1 1 ≠ 0 := by
        rcases hnon with h | h | h
        · exact sub_ne_zero.mpr h
        · exact (h hb).elim
        · exact (h hc).elim
      have hB01 : B 0 1=0 := by
        rw [hb, zero_mul] at h01
        exact (mul_eq_zero.mp h01).resolve_left ha
      have hB10 : B 1 0=0 := by
        rw [hc, zero_mul] at h10
        exact (mul_eq_zero.mp h10).resolve_left ha
      refine ⟨(B 0 0-B 1 1)/(A 0 0-A 1 1),
        B 1 1-((B 0 0-B 1 1)/(A 0 0-A 1 1))*A 1 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hb, hc, hB01, hB10]
      all_goals field_simp [ha]
      all_goals ring
    · refine ⟨B 1 0/A 1 0, B 1 1-(B 1 0/A 1 0)*A 1 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      all_goals field_simp [hc]
      all_goals nlinarith
  · refine ⟨B 0 1/A 0 1, B 1 1-(B 0 1/A 0 1)*A 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    all_goals field_simp [hb]
    all_goals nlinarith

/-- The centralizer is genuinely commutative; this is matrix algebra, not
an abstract group interface postulating centralizer properties. -/
theorem matrices_commute_of_common_nonscalar (A B C : Matrix (Fin 2) (Fin 2) ℝ)
    (hnon : A 0 0 ≠ A 1 1 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0)
    (hB : A*B=B*A) (hC : A*C=C*A) : B*C=C*B := by
  obtain ⟨s,t,rfl⟩ := commuting_matrix_scalar_representation A B hnon hB
  obtain ⟨u,v,rfl⟩ := commuting_matrix_scalar_representation A C hnon hC
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  module

end WP.Geometry.HyperbolicThin
