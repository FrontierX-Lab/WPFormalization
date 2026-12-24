import Papers.WP.Proof.Analysis.FiniteExpTaylor
noncomputable section
namespace WP.V5.Task2.Foundations
/-- The finite ordered compositions of n into k positive parts. -/
def positiveCompositions (n k : ℕ) : Finset (Fin k → Fin (n+1)) := by
  classical
  exact Finset.univ.filter (fun a => (∀ i, 0 < (a i).val) ∧ ∑ i, (a i).val = n)

end WP.V5.Task2.Foundations
