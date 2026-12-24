import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.GraphSeries

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.ActualBoundaryGraph
open scoped BigOperators

/-- The literal u degree-one and v degree-two unstable exterior caps. -/
def capDegrees (u v : ℕ) : Fin (u+v) → ℕ :=
  Fin.append (fun _ : Fin u => 1) (fun _ : Fin v => 2)

lemma capDegrees_one_or_two (u v : ℕ) (i : Fin (u+v)) :
    capDegrees u v i = 1 ∨ capDegrees u v i = 2 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Or.inl (by simp only [capDegrees,Fin.append_left])
  · exact Or.inr (by simp only [capDegrees,Fin.append_right])

lemma capDegrees_positive (u v : ℕ) (i : Fin (u+v)) : 1 ≤ capDegrees u v i := by
  have h := capDegrees_one_or_two u v i
  omega

lemma capDegrees_le_two (u v : ℕ) (i : Fin (u+v)) : capDegrees u v i ≤ 2 := by
  have h := capDegrees_one_or_two u v i
  omega

lemma capDegrees_sum (u v : ℕ) : (∑ i, capDegrees u v i) = u+2*v := by
  rw [Fin.sum_univ_add]
  simp only [capDegrees,Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

end WP.V5.Stage1.ActualBoundaryGraph
