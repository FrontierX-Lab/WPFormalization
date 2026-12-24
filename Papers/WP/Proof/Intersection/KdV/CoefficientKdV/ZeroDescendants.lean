import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.StringCoefficients
import Papers.WP.Proof.Intersection.PrimitivePositivity

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- The complete all-zero row is fixed by string, not by a finite genus check. -/
theorem tauCorrelator_zeros (n : ℕ) :
    tauCorrelator (List.replicate n (0:ℤ)) = if n=3 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := tauCorrelator_string (List.replicate n (0:ℤ)) (by simp)
    have hs : (∑ j ∈ Finset.range (List.replicate n (0:ℤ)).length,
        tauCorrelator (((List.replicate n (0:ℤ))[j]!-1)::
          (List.replicate n (0:ℤ)).eraseIdx j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j < n := by simpa using hj
      simp [hj']
    rw [hs, zero_add] at h
    have he : List.replicate n (0:ℤ) = [0,0] ↔ n=2 := by
      constructor
      · intro he
        have hl := congrArg List.length he
        simpa using hl
      · rintro rfl; rfl
    simp only [show n+1=3 ↔ n=2 by omega]
    simpa only [List.replicate_succ, he] using h

theorem tauCorrelator_sum_zero (L : List ℤ) (hL : ∀ k ∈ L, 0 ≤ k) (hS : L.sum=0) :
    tauCorrelator L = if L.length=3 then 1 else 0 := by
  have he := WP.eq_replicate_zero_of_nonneg_sum L hL hS
  rw [he, tauCorrelator_zeros, List.length_replicate]

end WP.Analysis.DifferentialPolynomials
