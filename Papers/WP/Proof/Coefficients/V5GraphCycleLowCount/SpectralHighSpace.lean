import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.SpectralLowSpace

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset Matrix

lemma high_coordinates_energy_gt {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (q : ℝ) (y : EuclideanSpace ℝ n) (hy : y≠0)
    (hzero : ∀ i : n,hA.eigenvalues i≤q → hA.eigenvectorBasis.repr y i=0) :
    q*‖y‖^2 < inner ℝ y (Matrix.toEuclideanLin A y) := by
  classical
  have hsome : ∃ i : n,hA.eigenvectorBasis.repr y i≠0 := by
    by_contra hn
    push Not at hn
    have hz : hA.eigenvectorBasis.repr y=0 := by
      apply PiLp.ext
      intro i
      exact hn i
    exact hy (hA.eigenvectorBasis.repr.injective (hz.trans (hA.eigenvectorBasis.repr.map_zero).symm))
  have hnonneg (i : n) : 0≤(hA.eigenvalues i-q)*(hA.eigenvectorBasis.repr y i)^2 := by
    by_cases hi : hA.eigenvalues i≤q
    · rw [hzero i hi]
      simp
    · exact mul_nonneg (sub_nonneg.mpr (le_of_not_ge hi)) (sq_nonneg _)
  obtain ⟨i,hi⟩ := hsome
  have hiq : q<hA.eigenvalues i := by
    by_contra hn
    exact hi (hzero i (le_of_not_gt hn))
  have hp : 0<∑ j : n,(hA.eigenvalues j-q)*(hA.eigenvectorBasis.repr y j)^2 := by
    apply sum_pos'
    · intro j _; exact hnonneg j
    · exact ⟨i,mem_univ _,mul_pos (sub_pos.mpr hiq) (sq_pos_of_ne_zero hi)⟩
  rw [matrix_energy_coordinates hA,matrix_norm_coordinates hA,mul_sum]
  simp_rw [sub_mul] at hp
  rw [sum_sub_distrib] at hp
  linarith

end WP.V5.CoefficientsVolume.GraphCycleLowCount
